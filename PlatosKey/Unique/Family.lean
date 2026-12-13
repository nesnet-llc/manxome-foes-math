module

public import PlatosKey.Unique.Only
public import PlatosKey.Unique.Scale
public import PlatosKey.Unique.Eigen

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Uniform in the field, signal, row set, and computation history. -/
def Hard {P V : Type} [Fintype P] (Φ : Finset (Clause V)) (sel : P → V)
    (plant : Word V) (k : ℕ) :=
  ∀ d ≤ k, ∀ (K I J : Type) [Field K] [Fintype I]
    (B : Word P → J → I → K) (f : I → Word V → K),
    Signal Φ sel plant d B f →
      2^(Fintype.card P / 2) < (univ.filter (Accepts B)).card

theorem signals {P V : Type} [Fintype P] {Φ : Finset (Clause V)} {sel : P → V}
    {plant : Word V} {k d : ℕ} (h : Hard Φ sel plant k) (hd : d ≤ k)
    {K I T : Type} [Field K] [Fintype I] (M : T → I → I → K)
    (e : Word P → T → K) (sep : Function.Injective e) (f : I → Word V → K)
    (cert : Signal Φ sel plant d (pencil M e) f) :
    2^(Fintype.card P / 2) < Fintype.card I :=
  (h d hd K I _ _ _ cert).trans_le (dimension M e sep)

set_option maxHeartbeats 1200000 in
theorem family (k : ℕ) (hk : 0 < k) (P : Type) [Fintype P]
    (hp : Fintype.card P = lengthAt k) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (sel : P → V),
      Function.Injective sel ∧ Fintype.card P ≤ Fintype.card V ∧
      Fintype.card V + Φ.card ≤ 2^52 * Fintype.card P ∧
      (∀ w, Model Φ w ↔ w = fun _ => false) ∧ Hard Φ sel (fun _ => false) k := by
  obtain ⟨Q,finQ,A,nq,spA,exA,thA⟩ := obtain_graph P (2^125*k) 8 (2^89*k)
    (by omega) (by decide) (by unfold loss; omega) (by unfold lengthAt at hp; omega)
  obtain ⟨H,finH,G,nh,spG,exG,thG⟩ := obtain_graph P (2^88*k) (2^40) (36*k)
    (by omega) (by decide) (by unfold loss; omega) (by unfold lengthAt at hp; omega)
  have pos : 3 ≤ Fintype.card P := by unfold lengthAt at hp; omega
  have : Nonempty P := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨lo,hi⟩ := Net.size A G thA spG
  obtain ⟨Φ,cost,ok,safe⟩ := Net.compile A G (pos.trans lo) thA spG thG
  refine ⟨Net.V A G,inferInstance,Φ,Net.bit A G,fun _ _ e => Sum.inl.inj e,lo,?_,?_,?_⟩
  · unfold Net.cost at cost
    unfold lengthAt at hp
    omega
  · intro w
    rw [ok]
    exact ⟨Net.only A G spA (fun s m => exA s (by omega)) w,
      fun h => h.symm ▸ Net.plant A G⟩
  · intro d hd K I J field finI B f cert
    have x : Expands G (18*k+18*k) := fun s m => exG s (by omega)
    have init : ∀ z ∈ code A, ∀ q ∈ Φ, Holds G (18*k) (Net.view A G z) (input q) := by
      intro z hz q hq
      obtain ⟨s,ns,b⟩ := safe z hz q hq
      exact ⟨s,by omega,b⟩
    have count := kernels (D := 64*k) (code_add A) (Net.view A G) spG x (by omega)
      (Net.inLabels A G spG) (Net.inShared A G thA) init (Net.read A G) (Net.blank A G)
      (by omega) (by unfold lengthAt at hp; omega) cert
    have rate := code_size A
    rw [hp] at rate count ⊢
    exact many k _ _ _ hk (by omega) rate count

end
end PlatosKey.Unique
