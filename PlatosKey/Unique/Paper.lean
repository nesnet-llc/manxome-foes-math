module

public import PlatosKey.Unique.Lengths
public import PlatosKey.Unique.Full
public import PlatosKey.Unique.Compress

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! # Exponential limits on certified readouts of unique strict 3-CNF
The size measure counts all physical variables and clauses. The selected
positions are distinct. The witness is deliberately fixed and transparent.
See unique/paper/manuscript.md for the scope of this result. -/

theorem unique_readouts (k : ℕ) (hk : 0 < k) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V))
      (sel : Fin (lengthAt k) → V),
      Function.Injective sel ∧ lengthAt k ≤ Fintype.card V ∧
      Fintype.card V + Φ.card ≤ 2^52 * lengthAt k ∧
      (∃! w, Model Φ w) ∧ Model Φ (fun _ => false) ∧
      (∀ d ≤ k, ∀ (K I J : Type) [Field K] [Fintype I]
        (B : Word (Fin (lengthAt k)) → J → I → K) (f : I → Word V → K),
        Signal Φ sel (fun _ => false) d B f →
          2^(lengthAt k / 2) < (univ.filter (Accepts B)).card) ∧
      (∀ d ≤ k, ∀ (K I T : Type) [Field K] [Fintype I] (M : T → I → I → K)
        (e : Word (Fin (lengthAt k)) → T → K), Function.Injective e →
        ∀ f, ¬ Signal Φ sel (fun _ => false) d (pencil M e) f) ∧
      (∀ (K : Type) [Field K],
        Signal Φ sel (fun _ => false) (Fintype.card V)
          (pencil (scalar K (fun _ => false)) (label K)) (fun _ _ => 1) ∧
        ∀ z, Accepts (pencil (scalar K (fun _ => false)) (label K)) z ↔
          z = fun _ : Fin (lengthAt k) => false) := by
  obtain ⟨V,fin,Φ,sel,inj,lo,hi,u,h⟩ := family k hk _ (Fintype.card_fin (lengthAt k))
  rw [Fintype.card_fin] at lo hi
  have : Nonempty V := Fintype.card_pos_iff.mp (by unfold lengthAt at lo; omega)
  refine ⟨V,fin,Φ,sel,inj,lo,hi,⟨_,(u _).mpr rfl,fun x m => (u x).mp m⟩,
    (u _).mpr rfl,?_,?_,fun K _ => exact_signal K sel u⟩
  · intro d hd K I J fld fi B f cert
    have b := h d hd K I J B f cert
    rw [Fintype.card_fin] at b
    convert b using 1
    congr! 4
  · intro d hd K I T fld fi M e sep f
    have big : 2^128 ≤ lengthAt k := by unfold lengthAt; omega
    have small : Fintype.card V ≤ 2^53*lengthAt k := by omega
    refine impossible big lo small (m := lengthAt k / 2) (by omega)
      (by unfold lengthAt; omega) ?_ sep
    intro L U inst B g a
    simpa only [Fintype.card_fin] using h d hd K L U B g a

/-- The general-length bound also excludes all separating eigenvalue lists. -/
theorem no_eigen_readout (n : ℕ) (big : 3*2^128 ≤ n) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (sel : Fin n → V),
      Function.Injective sel ∧ n ≤ Fintype.card V ∧ Fintype.card V + Φ.card ≤ 2^53*n ∧
      (∀ w, Model Φ w ↔ w = fun _ => false) ∧
      ∀ d ≤ n / 2^128, ∀ (K I T : Type) [Field K] [Fintype I]
        (M : T → I → I → K) (e : Word (Fin n) → T → K), Function.Injective e →
        ∀ f, ¬ Signal Φ sel (fun _ => false) d (pencil M e) f := by
  obtain ⟨V,fin,Φ,t,inj,lo,hi,u,h⟩ := all_lengths n big _ (Fintype.card_fin n)
  refine ⟨V,fin,Φ,t,inj,lo,hi,u,?_⟩
  intro d hd K I T fld fi M e sep f
  exact impossible (n := n) (by omega) lo (by omega) le_rfl hd
    (fun L U _ B g a => h d hd K L U B g a) sep

end
end PlatosKey.Unique
