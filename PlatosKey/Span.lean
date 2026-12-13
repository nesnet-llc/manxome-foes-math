module

public import PlatosKey.Upper

@[expose] public section

namespace PlatosKey.Span

open Finset
open scoped Classical

/-! # The direct span rule from the research note

A signed square-free monomial is the indicator of assigning a set of
bits to a pattern. Taking all bits true gives an ordinary monomial.
The budget charges overlap twice, exactly as in the direct span test.
-/

variable {V K : Type} [Field K] {Φ : Finset (Clause V)} {d r : ℕ}

noncomputable def productTerm (s : Finset V) (b : Word V) (t : Finset V) (v : Word V)
    (a : K) (w : Word V) : K :=
  if Agree id s w b ∧ Agree id t w v then a else 0

def Term (Φ : Finset (Clause V)) (d : ℕ) (prev : Finset V → Word V → Prop)
    (f : Word V → K) : Prop :=
  ∃ s b t v a, s.card + t.card ≤ d ∧
    ((∃ c ∈ Φ, s = c.vars ∧ b = c.pattern) ∨ prev s b) ∧
    f = productTerm s b t v a

def Ban (Φ : Finset (Clause V)) (d : ℕ) : ℕ → Finset V → Word V → Prop
  | 0, _, _ => False
  | r+1, s, b => Ban Φ d r s b ∨
      s.card ≤ d ∧ ∃ (K : Type) (_ : Field K) (n : ℕ) (f : Fin n → Word V → K),
        (∀ i, Term Φ d (Ban Φ d r) (f i)) ∧
        Reads id s (fun w => ∑ i, f i w) ∧ (∑ i, f i b) ≠ 0

def Refutes (Φ : Finset (Clause V)) (d : ℕ) : Prop := ∃ r b, Ban Φ d r ∅ b

lemma transfer {s : Finset V} {u v : Word V} (e : Agree id s v u)
    (h : Banned Φ d r s u) : Banned Φ d r s v := by
  induction r with
  | zero => exact h.elim
  | succ r ih =>
    rcases h with old | ⟨F, inst, n, f, hf, loc, hn⟩
    · exact Or.inl (ih old)
    · exact Or.inr ⟨F, inst, n, f, hf, loc, fun he => hn ((loc v u e).symm.trans he)⟩

lemma product_reads (s : Finset V) (b : Word V) (t : Finset V) (v : Word V) (a : K) :
    Reads id (s ∪ t) (productTerm s b t v a) := by
  intro x y e
  have aux (u : Finset V) (hu : u ⊆ s ∪ t) (z : Word V) :
      Agree id u x z ↔ Agree id u y z :=
    ⟨fun h i hi => (e i (hu hi)).symm.trans (h i hi),
      fun h i hi => (e i (hu hi)).trans (h i hi)⟩
  simp only [productTerm, aux s subset_union_left, aux t subset_union_right]

/-- Arbitrarily many rounds and arbitrary choices of coefficient fields. -/
theorem embed {s : Finset V} {b : Word V} (h : Ban Φ d r s b) :
    Banned Φ d r s b := by
  induction r generalizing s b with
  | zero => exact h.elim
  | succ r ih =>
    rcases h with old | ⟨_, F, inst, n, f, hf, loc, hn⟩
    · exact Or.inl (ih old)
    refine Or.inr ⟨F, inst, n, f, ?_, loc, hn⟩
    intro i
    obtain ⟨u, z, t, v, a, le, src, eq⟩ := hf i
    rw [eq]
    refine ⟨u ∪ t, (card_union_le _ _).trans le, product_reads u z t v a, ?_⟩
    have nz (w) (hne : productTerm u z t v a w ≠ 0) : Agree id u w z := by
      by_contra hh
      exact hne (by simp [productTerm, hh])
    rcases src with ⟨c, hc, rfl, rfl⟩ | old
    · exact Or.inl ⟨c, hc, nz⟩
    · exact Or.inr (fun w hw => ⟨u, subset_union_left, transfer (nz w hw) (ih old)⟩)

/-- A conjunction of p failures can be written as a single signed
monomial times one of them, including when the conjunction is impossible. -/
theorem copies_term {p : ℕ} [Fact (Nat.Prime p)] (s : Finset (Upper.Copy V))
    {wt : Clause V → ZMod (p^2)} (hs : s ∈ (Upper.copies Φ wt).powersetCard p) :
    Term Φ (3*p) (Ban Φ (3*p) 0) (Upper.term p s) := by
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hs
  have hp : Nat.Prime p := Fact.out
  obtain ⟨i, hi⟩ := card_pos.mp (card.symm ▸ hp.pos : 0 < s.card)
  have hc := (mem_sigma.mp (sub hi)).1
  let u := s.biUnion fun j => j.fst.vars
  have hu : u.card ≤ 3*p := by
    have h : u.card ≤ ∑ j ∈ s, j.fst.vars.card := card_biUnion_le
    simpa [Clause.three, card, Nat.mul_comm] using h
  have subu : i.fst.vars ⊆ u := fun _ h => mem_biUnion.mpr ⟨i, hi, h⟩
  let t := u \ i.fst.vars
  have le : i.fst.vars.card + t.card ≤ 3*p := by
    rw [show t = u \ i.fst.vars from rfl, card_sdiff_of_subset subu]
    have := card_le_card subu
    omega
  by_cases h : ∃ v : Word V, ∀ j ∈ s, j.fst.fails v
  · obtain ⟨v, hv⟩ := h
    refine ⟨_, _, t, v, 1, le, Or.inl ⟨i.fst, hc, rfl, rfl⟩, ?_⟩
    funext w
    have iff : (∀ j ∈ s, j.fst.fails w) ↔
        Agree id i.fst.vars w i.fst.pattern ∧ Agree id t w v := by
      constructor
      · intro hw
        refine ⟨hw i hi, ?_⟩
        intro a ha
        obtain ⟨j, hj, hja⟩ := mem_biUnion.mp (mem_sdiff.mp ha).1
        exact (hw j hj a hja).trans (hv j hj a hja).symm
      · rintro ⟨fi, eq⟩ j hj a ha
        have e : w a = v a := by
          by_cases hai : a ∈ i.fst.vars
          · exact (fi a hai).trans (hv i hi a hai).symm
          · exact eq a (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨j,hj,ha⟩, hai⟩)
        exact e.trans (hv j hj a ha)
    simp only [Upper.term, productTerm, iff]
  · refine ⟨_, _, t, i.fst.pattern, 0, le, Or.inl ⟨i.fst, hc, rfl, rfl⟩, ?_⟩
    funext w
    have no : ¬∀ j ∈ s, j.fst.fails w := fun hw => h ⟨w, hw⟩
    simp [Upper.term, productTerm, no]

theorem one_round {p : ℕ} [Fact (Nat.Prime p)]
    (h : Weighted Φ (fun _ => (p : ZMod (p^2)))) (w : Word V) : Ban Φ (3*p) 1 ∅ w := by
  obtain ⟨wt, he⟩ := h
  let T := Upper.copies Φ wt
  let S := T.powersetCard p
  let e := (Fintype.equivFin S).symm
  let f := fun i => Upper.term p (e i).val
  have all (x : Word V) : ∑ i, f i x = 1 := by
    have h1 : (∑ i, f i x) = ∑ s : S, Upper.term p s.val x :=
      Equiv.sum_comp e (fun s => Upper.term p s.val x)
    rw [h1]
    change (∑ i ∈ S.attach, Upper.term p i.val x) = _
    rw [sum_attach S (fun s => Upper.term p s x)]
    unfold S
    rw [Upper.choose_identity]
    exact Upper.digit _ ((Upper.count _ _ _).trans (he x))
  exact Or.inr ⟨by simp, ZMod p, inferInstance, _, f, fun i => copies_term _ (e i).property,
    fun x y _ => (all x).trans (all y).symm, fun hz => one_ne_zero ((all w).symm.trans hz)⟩

end PlatosKey.Span

namespace PlatosKey.Upper

theorem one_round {V : Type} {p : ℕ} [Fact (Nat.Prime p)] {Φ : Finset (Clause V)}
    (h : Weighted Φ (fun _ => (p : ZMod (p^2)))) (w : Word V) :
    Banned Φ (3*p) 1 ∅ w :=
  Span.embed (Span.one_round h w)

end PlatosKey.Upper
