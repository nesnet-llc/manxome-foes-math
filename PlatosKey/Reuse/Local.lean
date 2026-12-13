module

public import PlatosKey.Transfer

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Local functions on list assignments. All equations are on the full product.
The injection and list requirements occur only in the vanishing condition. -/

variable {P H R : Type} [CommRing R]

def On (s : Finset P) (f : (P → H) → R) := ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

def Legal (L : P → Finset H) (s : Finset P) (x : P → H) :=
  (∀ i ∈ s, x i ∈ L i) ∧ Set.InjOn x ↑s

def Null (L : P → Finset H) (s : Finset P) (f : (P → H) → R) :=
  ∀ x, Legal L s x → f x = 0

inductive Pieces (A : Finset P → ((P → H) → R) → Prop) : ((P → H) → R) → Prop
  | zero : Pieces A 0
  | one {s f} : On s f → A s f → Pieces A f
  | plus {f g} : Pieces A f → Pieces A g → Pieces A (f + g)

def Low (d : ℕ) (f : (P → H) → R) := Pieces (fun s _ => s.card ≤ d) f

def Bad (L : P → Finset H) (d : ℕ) (f : (P → H) → R) :=
  Pieces (fun s g => s.card ≤ d ∧ Null L s g) f

def Miss (s : Finset P) (f : (P → H) → R) := Pieces (fun t _ => ¬s ⊆ t) f

def Lower (L : P → Finset H) (s : Finset P) (f : (P → H) → R) :=
  Pieces (fun t g => (t ⊆ s ∧ ¬s ⊆ t) ∧ Null L t g) f

variable {s t : Finset P} {L : P → Finset H} {f g : (P → H) → R}

omit [CommRing R] in
theorem On.up (hf : On s f) (h : s ⊆ t) : On t f :=
  fun x y e => hf x y fun i hi => e i (h hi)

theorem On.add (hf : On s f) (hg : On s g) : On s (f + g) := by
  intro x y e
  simp only [Pi.add_apply, hf x y e, hg x y e]

theorem Null.add (hf : Null L s f) (hg : Null L s g) : Null L s (f + g) := by
  intro x e
  simp [hf x e, hg x e]

theorem Legal.sub (hx : Legal L s x) (ht : t ⊆ s) : Legal L t x :=
  ⟨fun i hi => hx.1 i (ht hi), hx.2.mono (show (↑t : Set P) ⊆ ↑s from ht)⟩

variable {A B : Finset P → ((P → H) → R) → Prop}

theorem Pieces.map (h : Pieces A f) (e : ∀ s g, On s g → A s g → Pieces B g) :
    Pieces B f := by
  induction h with
  | zero => exact .zero
  | one a b => exact e _ _ a b
  | plus _ _ x y => exact x.plus y

theorem Miss.sub (a : Miss s f) (b : Miss s g) : Miss s (f - g) := by
  rw [sub_eq_add_neg]
  apply Pieces.plus a
  unfold Miss at *
  clear a
  induction b with
  | zero => rw [neg_zero]; exact .zero
  | one u h => exact .one (fun x y e => congrArg Neg.neg (u x y e)) h
  | plus _ _ ih jh => rw [neg_add]; exact ih.plus jh

theorem Lower.sub (a : Lower L s f) (b : Lower L s g) : Lower L s (f - g) := by
  rw [sub_eq_add_neg]
  apply Pieces.plus a
  unfold Lower at *
  clear a
  induction b with
  | zero => rw [neg_zero]; exact .zero
  | one u h =>
    exact .one (fun x y e => congrArg Neg.neg (u x y e)) ⟨h.1, fun x hx => by simp [h.2 x hx]⟩
  | plus _ _ ih jh => rw [neg_add]; exact ih.plus jh

def fixAt (i : P) (a : H) (x : P → H) : P → H := fun j => if j = i then a else x j

omit [CommRing R] in
theorem fixed (h : On s f) (i : P) (a : H) :
    On (s.erase i) (fun x => f (fixAt i a x)) := by
  intro x y e
  apply h
  intro j hj
  by_cases hji : j = i
  · simp [fixAt, hji]
  · simp [fixAt, hji, e j (mem_erase.mpr ⟨hji,hj⟩)]

def diff (a : P → H) : List P → ((P → H) → R) → ((P → H) → R)
  | [], f => f
  | i :: u, f => diff a u (f - fun x => f (fixAt i (a i) x))

theorem diff_add (a : P → H) (u : List P) (f g : (P → H) → R) :
    diff a u (f + g) = diff a u f + diff a u g := by
  induction u generalizing f g with
  | nil => rfl
  | cons i u ih =>
    simp only [diff]
    rw [← ih]
    congr 1
    ext x
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

theorem diff_zero (a : P → H) (u : List P) :
    diff a u (0 : (P → H) → R) = 0 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [diff, show ((0 : (P → H) → R) - fun x => (0 : (P → H) → R) (fixAt i (a i) x)) = 0
      from sub_self _, ih]

theorem diff_absent (a : P → H) (u : List P) (i : P) (hi : i ∈ u)
    (h : On t f) (ht : i ∉ t) : diff a u f = 0 := by
  induction u generalizing f with
  | nil => simp at hi
  | cons j u ih =>
    rw [diff]
    rcases List.mem_cons.mp hi with e | e
    · subst j
      have he : (fun x => f (fixAt i (a i) x)) = f := by
        funext x
        exact h _ _ fun k hk => ite_eq_right (show k ≠ i from fun eq => ht (eq ▸ hk))
      rw [he, sub_self, diff_zero]
    · apply ih e
      have q := (fixed h j (a j)).up (erase_subset _ _)
      exact fun x y e => congrArg₂ (· - ·) (h x y e) (q x y e)

theorem Miss.diff_eq (h : Miss s f) (a : P → H) : diff a s.toList f = 0 := by
  unfold Miss at h
  induction h with
  | zero => exact diff_zero _ _
  | @one t g onT ht =>
    obtain ⟨i,hi,no⟩ := not_subset.mp ht
    exact diff_absent _ _ i (mem_toList.mpr hi) onT no
  | plus _ _ ih jh => rw [diff_add, ih, jh, add_zero]

def Private (L : P → Finset H) (s : Finset P) (a : P → H) :=
  ∀ i ∈ s, a i ∈ L i ∧ ∀ j ∈ s, j ≠ i → a i ∉ L j

theorem legal_fix {a x : P → H} (ha : Private L s a) {i : P} (hi : i ∈ s)
    (hx : Legal L (s.erase i) x) : Legal L s (fixAt i (a i) x) := by
  have aux (j) (hj : j ∈ s) (ne : j ≠ i) := hx.1 j (mem_erase.mpr ⟨ne,hj⟩)
  constructor
  · intro j hj
    by_cases ne : j = i
    · subst j; simpa [fixAt] using (ha i hi).1
    · simpa [fixAt,ne] using aux j hj ne
  · intro j hj k hk e
    by_cases u : j = i <;> by_cases v : k = i
    · exact u.trans v.symm
    · simp [fixAt,u,v] at e
      exact False.elim ((ha i hi).2 k hk v (e.symm ▸ aux k hk v))
    · simp [fixAt,u,v] at e
      exact False.elim ((ha i hi).2 j hj u (e ▸ aux j hj u))
    · exact hx.2 (mem_erase.mpr ⟨u,hj⟩) (mem_erase.mpr ⟨v,hk⟩) (by simpa [fixAt,u,v] using e)

theorem private_drop {a : P → H} (ha : Private L s a) (hs : On s f)
    (hn : Null L s f) (hm : Miss s f) : Lower L s f := by
  have aux (u : List P) (mem : ∀ i ∈ u, i ∈ s) (g : (P → H) → R)
      (hg : On s g) (ng : Null L s g) : Lower L s (g - diff a u g) := by
    induction u generalizing g with
    | nil => rw [diff, sub_self]; exact Pieces.zero
    | cons i u ih =>
      have hi := mem i (by simp)
      let r := fun x => g (fixAt i (a i) x)
      have hr : Null L (s.erase i) r := fun x hx => ng _ (legal_fix ha hi hx)
      have lo : Lower L s r :=
        .one (fixed hg _ _) ⟨⟨erase_subset _ _,fun e => notMem_erase _ _ (e hi)⟩,hr⟩
      have hh := (fixed hg i (a i)).up (erase_subset _ _)
      have p := ih (fun j hj => mem j (by simp [hj])) (g-r)
        (fun x y e => congrArg₂ (· - ·) (hg x y e) (hh x y e))
        (fun x hx => sub_eq_zero.mpr ((ng x hx).trans (hr x (hx.sub (erase_subset _ _))).symm))
      rw [diff, show g - diff a u (g-r) = (g-r - diff a u (g-r)) + r by
        ext; simp; ring]
      exact Pieces.plus p lo
  simpa [hm.diff_eq a] using aux s.toList (by simp) f hs hn

end
end PlatosKey.Reuse
