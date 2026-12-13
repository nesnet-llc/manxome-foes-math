module

public import PlatosKey.Integer.Obstruction
public import PlatosKey.Integer.Selector

@[expose] public section

namespace PlatosKey.Integer

/-! # Incompleteness and the distance to one Boolean split

The input size counts variables plus clauses. The direct system admits
arbitrary moduli and nonunit targets. Split uses two nonconstant outputs
and Boolean case analysis, a strictly different rule.
-/

/-- A single formula at each budget d. The same integral table excludes
nonzero constants even if the coefficient ring can be chosen arbitrarily. -/
theorem separation (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (v : V),
      ¬Satisfiable Φ ∧ size Φ ≤ 10560 * (d+6)^2 + 1 ∧
      (∃ y, Point Φ d y) ∧ ¬Refutation Φ d ∧
      (∀ (R : Type) [CommRing R] (b : R), Coeff Φ d b → b = 0) ∧
      Split Φ v ∧
      (∀ k ≥ 2, ∀ y, Point Φ k y → y {v} ≠ 0 ∧ y {v} ≠ 1) ∧
      Refutation Φ (Fintype.card V - 3) := by
  obtain ⟨X,Y,fx,fy,A,D,ca,cb,h,s,y,hy⟩ := construction d
  have split := join_split ca cb
  exact ⟨Pair A D,inferInstance,join A D,none,h,s,⟨y,hy⟩,hy.blocks,
    fun _ _ _ cert => hy.zero cert, split, fun _ le _ p => split.nonBoolean p le,
    complete_iff.mpr h⟩

/-- For arbitrarily large formulas every successful direct degree r
obeys N ≤ 42241 r², even though two degree-two selector identities suffice. -/
theorem degree_lower_bound (threshold : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (v : V),
      threshold < size Φ ∧ ¬Satisfiable Φ ∧ Split Φ v ∧
      (∃ y, Point Φ (threshold+4) y) ∧
      (∀ r, Refutation Φ r → size Φ ≤ 42241 * r^2) ∧
      Refutation Φ (Fintype.card V - 3) := by
  obtain ⟨V,f,Φ,v,unsat,small,pt,hard,_,split,_,full⟩ := separation (threshold+4)
  have lower (r : ℕ) (h : Refutation Φ r) : threshold + 4 < r :=
    lt_of_not_ge fun le => hard (h.mono le)
  have grows := lower _ full
  refine ⟨V,f,Φ,v,by unfold size; omega,unsat,split,pt,?_,full⟩
  intro r h
  have hr := lower r h
  have sq := Nat.pow_le_pow_left (show threshold+4+6 ≤ 2*r by omega) 2
  have pos : 1 ≤ r^2 := by have := Nat.pow_le_pow_left (show 1 ≤ r by omega) 2; simpa using this
  calc
    _ ≤ 10560 * (threshold+4+6)^2 + 1 := small
    _ ≤ 10560 * (2*r)^2 + r^2 := Nat.add_le_add (Nat.mul_le_mul_left _ sq) pos
    _ = 42241 * r^2 := by ring

/-- Negation of the uniform completeness claim with all quantifiers explicit. -/
theorem incomplete :
    ¬∃ d : ℕ, ∀ (V : Type) [Fintype V] (Φ : Finset (Clause V)),
      ¬Satisfiable Φ → Refutation Φ d := by
  rintro ⟨d,complete⟩
  obtain ⟨V,inst,Φ,h,_,_,block⟩ := no_fixed_degree d
  exact block (complete V Φ h)

end PlatosKey.Integer
