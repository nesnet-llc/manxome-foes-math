module

public import PlatosKey.Local
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Pi

@[expose] public section

namespace PlatosKey
open Finset

/-! # Row and column views of a modular flow

A query reveals an entire row or column. Every wire of a local encoding
will be read from just one such view. -/

abbrev Grid (I J R : Type) := I → J → R
abbrev Stars (I J : Type) := Finset (I ⊕ J)

variable {I J R K : Type} [Fintype I] [Fintype J] [CommRing R]

def row (x : Grid I J R) (i : I) := ∑ j, x i j
def col (x : Grid I J R) (j : J) := ∑ i, x i j

def Good (s : Stars I J) (x : Grid I J R) : Prop :=
  (∀ i, Sum.inl i ∈ s → row x i = 1) ∧ (∀ j, Sum.inr j ∈ s → col x j = 1)

def Seen (s : Stars I J) (x y : Grid I J R) : Prop :=
  ∀ i j, Sum.inl i ∈ s ∨ Sum.inr j ∈ s → x i j = y i j

omit [Fintype I] [Fintype J] [CommRing R] in
theorem Seen.mono {s t : Stars I J} {x y : Grid I J R} (h : Seen t x y)
    (hst : s ⊆ t) : Seen s x y :=
  fun i j hij => h i j (hij.imp (fun hi => hst hi) (fun hj => hst hj))

def Looks (s : Stars I J) (f : Grid I J R → K) :=
  ∀ x y, Seen s x y → f x = f y

/-- Local means for a specified pin. Each mean only needs the right support
on the stars it was asked to reveal. -/
structure Atlas (K : Type) [Field K] (d : ℕ) (s : Stars I J) (x : Grid I J R) where
  law : Stars I J → Mean (Grid I J R) K
  marg : ∀ u, u.card ≤ d → ∀ t ⊆ u, ∀ f, Looks t f → (law u).eval f = (law t).eval f
  support : ∀ u, u.card ≤ d → ∀ f c,
    (∀ y, Seen s y x → Good u y → f y = c) → (law u).eval f = c

variable [DecidableEq I] [DecidableEq J]

def dotAt {L : Type} [DecidableEq L] (a : L) (r : R) (b : L) :=
  if b = a then r else 0

def spike (a : I) (b : J) (r : R) : Grid I J R := fun i j =>
  dotAt b (dotAt a r i) j

omit [Fintype I] in
@[simp] theorem row_spike (a : I) (b : J) (r : R) (i : I) :
    row (spike a b r) i = dotAt a r i := by simp [row, spike, dotAt]

omit [Fintype J] in
@[simp] theorem col_spike (a : I) (b : J) (r : R) (j : J) :
    col (spike a b r) j = dotAt b r j := by
  by_cases h : j = b <;> simp [col, spike, dotAt, h]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
@[simp] theorem row_add (x y : Grid I J R) (i : I) : row (x+y) i = row x i + row y i :=
  by simp [row, sum_add_distrib]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem col_add (x y : Grid I J R) (j : J) : col (x+y) j = col x j + col y j :=
  by simp [col, sum_add_distrib]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
@[simp] theorem row_sub (x y : Grid I J R) (i : I) : row (x-y) i = row x i - row y i :=
  by simp [row, sum_sub_distrib]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
@[simp] theorem col_sub (x y : Grid I J R) (j : J) : col (x-y) j = col x j - col y j :=
  by simp [col, sum_sub_distrib]

/-- Correct prescribed margins using a row and a column outside the pin. -/
theorem prescribe (s : Stars I J) (x : Grid I J R)
    (a : I) (b : J) (ha : Sum.inl a ∉ s) (hb : Sum.inr b ∉ s)
    (r : I → R) (c : J → R) (total : ∑ i, r i = ∑ j, c j)
    (hr : ∀ i, Sum.inl i ∈ s → row x i = r i)
    (hc : ∀ j, Sum.inr j ∈ s → col x j = c j) :
    ∃ y, Seen s y x ∧ row y = r ∧ col y = c := by
  let y : Grid I J R := fun i j => x i j + dotAt b (r i - row x i) j
  have hy : row y = r := by
    funext i
    change (∑ j, (x i j + dotAt b (r i - row x i) j)) = _
    rw [sum_add_distrib]
    simp [dotAt, row]
  have ht : ∑ j, (c j - col y j) = 0 := by
    rw [sum_sub_distrib, ← total, ← hy]
    exact sub_eq_zero.mpr (sum_comm)
  have he : Seen s y x := by
    intro i j h
    rcases h with hi|hj
    · simp [y, dotAt, hr i hi]
    · have : j ≠ b := by rintro rfl; contradiction
      simp [y, dotAt, this]
  refine ⟨fun i j => y i j + dotAt a (c j - col y j) i, ?_, ?_, ?_⟩
  · intro i j h
    rw [← he i j h]
    rcases h with hi|hj
    · have : i ≠ a := by rintro rfl; contradiction
      simp [dotAt, this]
    · have hj' : col y j = c j :=
        (sum_congr rfl (fun i _ => he i j (.inr hj))).trans (hc j hj)
      simp [dotAt, hj']
  · funext i
    change (∑ j, (y i j + dotAt a (c j - col y j) i)) = _
    rw [sum_add_distrib]
    change row y i + _ = _
    rw [hy]
    by_cases hi : i = a <;> simp [dotAt, hi, ht]
  · funext j
    change (∑ i, (y i j + dotAt a (c j - col y j) i)) = _
    rw [sum_add_distrib]
    simp [dotAt, col]

omit [Fintype J] in
theorem outsideRow (s : Stars I J) (h : s.card < Fintype.card I) :
    ∃ a, Sum.inl a ∉ s := by
  by_contra! hn
  have : (univ : Finset I) ⊆ s.toLeft := by simpa [subset_iff] using hn
  have := (card_le_card this).trans card_toLeft_le
  simp at this
  omega

omit [Fintype I] in
theorem outsideCol (s : Stars I J) (h : s.card < Fintype.card J) :
    ∃ a, Sum.inr a ∉ s := by
  by_contra! hn
  have : (univ : Finset J) ⊆ s.toRight := by simpa [subset_iff] using hn
  have := (card_le_card this).trans card_toRight_le
  simp at this
  omega

end PlatosKey
