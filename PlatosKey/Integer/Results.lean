module

public import PlatosKey.Integer.Main
public import PlatosKey.Integer.Marginals

@[expose] public section

namespace PlatosKey.Integer

/-- Any level-(d+3) signed integer solution blocks the stated direct
degree, regardless of the coefficient ring and the chosen constant. -/
theorem local_barrier {V : Type} [Fintype V] {Φ : Finset (Clause V)} {d : ℕ}
    (h : LocalTables Φ (d+3)) {R : Type} [CommRing R] {b : R}
    (cert : Coeff Φ d b) : b = 0 := by
  obtain ⟨_,p⟩ := from_local h
  exact p.zero cert

/-- The local-table obstruction and the short two-output proof occur
on exactly the same Boolean formula. -/
theorem local_separation (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (v : V),
      size Φ ≤ 10560 * (d+6)^2 + 1 ∧ ¬Satisfiable Φ ∧
      LocalTables Φ (d+3) ∧ ¬Refutation Φ d ∧ Split Φ v := by
  obtain ⟨V,f,Φ,v,h,sz,pt,hard,_,split,_⟩ := separation d
  exact ⟨V,f,Φ,v,sz,h,point_iff_local.mp pt,hard,split⟩

end PlatosKey.Integer
