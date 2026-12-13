module

public import PlatosKey.Transfer

@[expose] public section

namespace PlatosKey
open Finset

/-! # Constant-weight certificates on strict clauses

A legal clause must be true on every word in at least one prescribed local
relation. The cost counts truth tables of at most three bits. Each table
uses at most eight strict clauses, including padding. -/

open scoped Classical

variable {V R A : Type} [CommRing R]

noncomputable def failVal (R : Type) [CommRing R] (c : Clause V) (w : Word V) : R :=
  if c.fails w then 1 else 0

def Weighted (Φ : Finset (Clause V)) (f : Word V → R) :=
  ∃ wt : Clause V → R, ∀ w, ∑ c ∈ Φ, wt c * failVal R c w = f w

theorem Weighted.weaken {Φ Ψ : Finset (Clause V)} {f : Word V → R}
    (h : Weighted Φ f) (sub : Φ ⊆ Ψ) : Weighted Ψ f := by
  obtain ⟨wt, eq⟩ := h
  refine ⟨fun c => if c ∈ Φ then wt c else 0, fun w => ?_⟩
  rw [← sum_subset sub (by intro c _ hc; simp [hc]), ← eq w]
  exact sum_congr rfl (fun c hc => by simp [hc])

theorem Weighted.unsat {Φ : Finset (Clause V)} {b : R} (hb : b ≠ 0)
    (h : Weighted Φ (fun _ => b)) : ¬Satisfiable Φ := by
  obtain ⟨wt, eq⟩ := h
  rintro ⟨w, sat⟩
  exact hb ((eq w).symm.trans (sum_eq_zero (fun c hc => by simp [failVal, sat c hc])))

def Cost (ok : A → Word V → Prop) (n : ℕ) (f : Word V → R) : Prop :=
  ∃ Φ : Finset (Clause V), Φ.card ≤ 8*n ∧
    (∀ c ∈ Φ, ∃ a, ∀ w, ok a w → ¬c.fails w) ∧ Weighted Φ f

namespace Cost

variable {ok : A → Word V → Prop} {m n : ℕ} {f g : Word V → R}

theorem zero : Cost ok 0 (fun _ => (0:R)) :=
  ⟨∅, by simp, by simp, fun _ => 0, by simp⟩

theorem mono (h : Cost ok m f) (le : m ≤ n) : Cost ok n f := by
  obtain ⟨Φ, hc, h⟩ := h
  exact ⟨Φ, by omega, h⟩

theorem eq (h : Cost ok n f) (he : ∀ w, f w = g w) : Cost ok n g := (funext he : f = g) ▸ h

theorem add (h : Cost ok m f) (k : Cost ok n g) : Cost ok (m+n) (fun w => f w + g w) := by
  obtain ⟨Φ, hc, hl, hf⟩ := h
  obtain ⟨Ψ, kc, kl, hg⟩ := k
  obtain ⟨u, hu⟩ := hf.weaken (subset_union_left (s₂ := Ψ))
  obtain ⟨v, hv⟩ := hg.weaken (show Ψ ⊆ Φ ∪ Ψ from subset_union_right)
  refine ⟨Φ ∪ Ψ, (card_union_le _ _).trans (by omega), ?_, fun c => u c + v c, ?_⟩
  · intro c h
    exact (mem_union.mp h).elim (hl c) (kl c)
  · intro w
    simp only [add_mul, sum_add_distrib, hu, hv]

theorem mul (a : R) (h : Cost ok n f) : Cost ok n (fun w => a * f w) := by
  obtain ⟨Φ, hc, hl, wt, he⟩ := h
  exact ⟨Φ, hc, hl, fun c => a * wt c, fun w => by simp only [← he, mul_sum, mul_assoc]⟩

theorem sub (h : Cost ok m f) (k : Cost ok n g) : Cost ok (m+n) (fun w => f w - g w) :=
  (h.add (k.mul (-1))).eq (by intro; ring)

theorem sum {ι : Type} (s : Finset ι) (F : ι → Word V → R)
    (h : ∀ i ∈ s, Cost ok n (F i)) :
    Cost ok (s.card * n) (fun w => ∑ i ∈ s, F i w) := by
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R := R) (ok := ok))
  | @insert i s hi ih =>
    simpa only [card_insert_of_notMem hi, add_mul, one_mul, sum_insert hi, Nat.add_comm] using
      (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- Padding, diagonal restriction, and expansion in one lemma.
The eight patterns partition the cube. Zero-weight patterns are dropped. -/
theorem table (size : ∃ u : Finset V, 3 ≤ u.card) (a : A)
    (s : Finset V) (hs : s.card ≤ 3) (loc : Reads id s f)
    (valid : ∀ w, ok a w → f w = 0) : Cost ok 1 f := by
  obtain ⟨u, hu⟩ := size
  obtain ⟨t, hst, _, ht⟩ := exists_subsuperset_card_eq
    (show s ⊆ s ∪ u from subset_union_left) hs (hu.trans (card_le_card subset_union_right))
  let extend (b : t → Bool) : Word V := fun i => if h : i ∈ t then b ⟨i,h⟩ else false
  let cl (b : t → Bool) : Clause V := ⟨t, ht, extend b⟩
  let Φ := (univ.filter (fun b => f (extend b) ≠ 0)).image cl
  have agree (c : Clause V) (hc : c ∈ Φ) (w) (hw : c.fails w) : f w = f c.pattern := by
    obtain ⟨b, _, rfl⟩ := mem_image.mp hc
    exact (loc.mono hst) _ _ hw
  have nz (c : Clause V) (hc : c ∈ Φ) : f c.pattern ≠ 0 := by
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hb).2
  refine ⟨Φ, ?_, ?_, fun c => f c.pattern, ?_⟩
  · have h : Φ.card ≤ Fintype.card (t → Bool) := card_image_le.trans (card_le_univ _)
    simpa [ht] using h
  · intro c hc
    exact ⟨a, fun w h hw => nz c hc ((agree _ hc w hw).symm.trans (valid _ h))⟩
  · intro w
    let b : t → Bool := fun i => w i.val
    have hit : (cl b).fails w := by
      change ∀ i, i ∈ t → w i = extend b i
      intro i hi
      simp [extend, hi, b]
    have self : f w = f (extend b) := (loc.mono hst) _ _ hit
    by_cases h : f w = 0
    · rw [h]
      apply sum_eq_zero
      intro c hc
      have nh : ¬c.fails w := fun hw => nz c hc ((agree _ hc _ hw).symm.trans h)
      simp [failVal, nh]
    · have hb : cl b ∈ Φ := mem_image_of_mem _ (mem_filter.mpr
        ⟨mem_univ _, fun e => h (self.trans e)⟩)
      rw [sum_eq_single_of_mem (cl b) hb]
      · simpa only [failVal, ite_eq_left hit, mul_one] using self.symm
      · intro c hc hn
        have nh : ¬c.fails w := by
          obtain ⟨b', _, rfl⟩ := mem_image.mp hc
          intro hw
          apply hn
          apply congrArg cl
          funext i
          have h' : w i.val = extend b' i.val := hw i.val i.property
          simpa [extend, i.property, b] using h'.symm
        simp [failVal, nh]

theorem triple (size : ∃ u : Finset V, 3 ≤ u.card) (a : A) (i j k : V)
    (h : ∀ x y : Word V, x i = y i → x j = y j → x k = y k → f x = f y)
    (valid : ∀ w, ok a w → f w = 0) : Cost ok 1 f := by
  apply table size a {i,j,k} _ _ valid
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (by simp)))
  · exact fun x y e => h x y (e i (by simp)) (e j (by simp)) (e k (by simp))

end Cost

end PlatosKey
