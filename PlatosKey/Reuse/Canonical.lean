module

public import PlatosKey.Reuse.Bridge

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! A Block stores a total word for convenience. Canonicalization discards
every bit outside its scope, preserving all inference rules. -/

variable {V R : Type} [CommRing R] {Φ : Finset (Clause V)} {c : Block V}
  {B : Finset (Block V)} {d : ℕ} {f : Word V → R}

def canonical (b : Block V) : Block V :=
  ⟨b.vars,fun i => if i ∈ b.vars then b.pat i else false⟩

def cost (B : Finset (Block V)) := (B.image canonical).card

theorem canonical_hit (b : Block V) (w : Word V) : (canonical b).hit w ↔ b.hit w := by
  change (∀ i ∈ b.vars, w i = if i ∈ b.vars then b.pat i else false) ↔ _
  exact forall_congr' fun i => forall_congr' fun hi => by rw [ite_eq_left hi]

theorem normalize (h : Derive Φ B c d f) :
    Derive Φ (B.image canonical) (canonical c) d f := by
  induction h with
  | @seed _ _ _ _ b kn n loc imp =>
    rcases kn with old | prev
    · exact .seed (.inl old) n loc (fun w a => imp w ((canonical_hit _ _).mp a))
    · exact .seed (.inr (mem_image_of_mem _ prev)) n loc
        (fun w a ne => (canonical_hit _ _).mpr (imp w ((canonical_hit _ _).mp a) ne))
  | add _ _ a b => exact .add a b
  | mul _ l a ih => exact .mul ih l a
  | change _ n a b e ih => exact .change ih n a b e
  | linear a z p _ ih => exact .linear a z p ih

theorem normalized (h : Refutes Φ d B) : Refutes Φ d (B.image canonical) := by
  constructor
  · have run := h.1
    clear h
    induction run with
    | nil => rw [image_empty]; exact .nil
    | step _ l ih =>
      obtain ⟨T,inst,b,nb,p⟩ := l
      rw [image_insert]
      exact ih.step ⟨T,inst,b,nb,normalize p⟩
  · exact mem_image.mpr ⟨bot V,h.2,by simp [canonical,bot]⟩

/-- One formula works at every total degree within the stated budget. -/
theorem uniform (k : ℕ) (pos : 0 < k) :
    ∃ Φ : Finset (Clause (PHP.Bit (512*k))), ¬Satisfiable Φ ∧
      k ≤ size Φ ∧ size Φ + 1 ≤ 2^34 * k^3 ∧
      ∀ d, d*d ≤ 5*k → ∀ B, Refutes Φ d B → 2^k ≤ cost B := by
  obtain ⟨Φ,n,enc,no⟩ := PHP.instance_exists (512*k)
  refine ⟨Φ,no,?_,?_,?_⟩
  · rw [size,PHP.num_bits,PHP.bits,Nat.add_mul,Nat.one_mul]
    omega
  · rw [size,PHP.num_bits]
    exact (Nat.add_le_add (Nat.add_le_add le_rfl n) le_rfl).trans (cubic k pos)
  · let inst : Nonempty (PHP.Hole (512*k)) := ⟨⟨0,by omega⟩⟩
    intro d cap B r
    have a : d ≤ d*d := by
      cases d with
      | zero => simp
      | succ m => exact Nat.le_mul_of_pos_right _ (by omega)
    have u : budget (d+d) ≤ 32*k := by
      rw [show budget (d+d) = 4*(d*d)+2*d by unfold budget; ring]
      omega
    exact exponential (b := 32*k) (by simp [PHP.Row]; omega) (by simp [PHP.Hole]; omega)
      (by omega) (by omega) u le_rfl enc (normalized r)

theorem no_shared_polynomial :
    ¬ ∃ d A r : ℕ, ∀ (V : Type) [Fintype V] (Φ : Finset (Clause V)), ¬Satisfiable Φ →
       ∃ B, Refutes Φ d B ∧ cost B ≤ A * (size Φ + 1)^r := by
  rintro ⟨d,A,r,h⟩
  apply no_polynomial
  refine ⟨d,A,r,?_⟩
  intro V inst Φ no
  obtain ⟨B,ref,n⟩ := h V Φ no
  exact ⟨_,normalized ref,n⟩

end
end PlatosKey.Reuse
