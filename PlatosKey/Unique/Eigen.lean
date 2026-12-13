module

public import PlatosKey.Unique.Readout

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A joint eigenvalue list separating words forces independent vectors.
The maps need not commute on the ambient space. -/
variable {P I T X K : Type} [Field K] [Fintype I]

omit [Fintype I] in
theorem eigen_independent [Fintype X] (M : T → (I → K) →ₗ[K] (I → K))
    (e : X → T → K) (sep : Function.Injective e) (v : X → I → K)
    (live : ∀ x, v x ≠ 0) (eig : ∀ x t, M t (v x) = e x t • v x) :
    LinearIndependent K v := by
  have aux (s : Finset X) (g : X → K) (h : ∑ x ∈ s, g x • v x = 0) :
      ∀ i ∈ s, g i = 0 := by
    induction s using Finset.strongInductionOn generalizing g with
    | _ s ih =>
      intro i hi
      by_cases a : ∀ x ∈ s, x = i
      · rw [show s = {i} by ext x; simp; grind,sum_singleton] at h
        exact (smul_eq_zero.mp h).resolve_right (live i)
      push Not at a
      obtain ⟨j,hj,ne⟩ := a
      obtain ⟨t,ht⟩ := Function.ne_iff.mp (sep.ne ne.symm)
      let f := fun x => g x * (e x t - e j t)
      have z : ∑ x ∈ s.erase j, f x • v x = 0 := by
        rw [sum_erase_eq_sub hj,show f j = 0 by simp [f],zero_smul,sub_zero]
        let L := M t - e j t • (LinearMap.id : (I → K) →ₗ[K] (I → K))
        have y := congrArg L h
        rw [map_sum,map_zero] at y
        refine Eq.trans (sum_congr rfl ?_) y
        intro x _
        rw [map_smul]
        simp only [L,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,eig,
          ← sub_smul,smul_smul,f]
      exact (mul_eq_zero.mp (ih _ (erase_ssubset hj) f z i
        (mem_erase.mpr ⟨ne.symm,hi⟩))).resolve_right (sub_ne_zero.mpr ht)
  exact Fintype.linearIndependent_iff.mpr fun g h i => aux _ g h i (mem_univ _)

def pencil (M : T → I → I → K) (e : Word P → T → K) (z : Word P) (j : T × I) (i : I) :=
  M j.1 j.2 i - if i = j.2 then e z j.1 else 0

def action (N : I → I → K) : (I → K) →ₗ[K] (I → K) where
  toFun v j := ∑ i, N j i * v i
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' c x := by ext; simp [mul_sum,mul_left_comm]

theorem dimension [Fintype P] (M : T → I → I → K) (e : Word P → T → K)
    (sep : Function.Injective e) :
    (univ.filter (Accepts (pencil M e))).card ≤ Fintype.card I := by
  let S := univ.filter (Accepts (pencil M e))
  have each (x : ↥S) : Accepts (pencil M e) x.val := (mem_filter.mp x.property).2
  unfold Accepts at each
  choose v live ev using each
  have eig (x : ↥S) (t) : action (M t) (v x) = e x.val t • v x := by
    ext j
    have h := ev x (t,j)
    simp only [pencil,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq',mem_univ,
      ite_true,sub_eq_zero] at h
    exact h
  have b := (eigen_independent (fun t => action (M t)) _ (sep.comp Subtype.val_injective)
    v live eig).fintype_card_le_finrank
  simpa only [Module.finrank_pi,Fintype.card_coe] using b

end
end PlatosKey.Unique
