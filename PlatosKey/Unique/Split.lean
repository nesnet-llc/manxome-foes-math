module

public import PlatosKey.Unique.Sample

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Split crowded holes into bins. Neighbourhoods cannot shrink under
splitting. The new right degree is at most six times the original density. -/
variable {P H : Type} [Fintype P] [Fintype H] {G : Graph P H}

theorem incidences (a : Sparse G) : ∑ h, (rows G h).card ≤ Fintype.card P * 6 := by
  calc
    _ = ∑ h, ∑ i, if h ∈ G i then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro h _
      rw [← sum_filter,sum_const_nat (m := 1) (by intros; rfl),mul_one]
      rfl
    _ = _ := sum_comm
    _ ≤ ∑ _i : P, 6 := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter,sum_const_nat (m := 1) (by intros; rfl),mul_one]
      exact (card_le_card (show univ.filter (fun h => h ∈ G i) ⊆ G i from
        fun _ h => (mem_filter.mp h).2)).trans (a i)
    _ = _ := by simp

def ix (G : Graph P H) (h : H) (i : P) : ℕ :=
  if e : i ∈ rows G h then ((rows G h).equivFin ⟨i,e⟩).val else 0

theorem split_graph {R t : ℕ} (hp : Fintype.card P = R * Fintype.card H)
    (pR : 0 < R) (a : Sparse G) (b : Expands G t) :
    ∃ (J : Type) (_ : Fintype J) (D : Graph P J), Fintype.card J ≤ 2*Fintype.card H ∧
      Sparse D ∧ Expands D t ∧ Thin D (6*R) := by
  let L := 6*R
  have pos : 0 < L := Nat.mul_pos (by decide) pR
  let q (h) := (rows G h).card / L
  let bins := univ.biUnion (fun h => (range (q h+1)).image (Prod.mk h))
  have n : bins.card ≤ 2*Fintype.card H := by
    have z : ∑ h, q h ≤ Fintype.card H := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [sum_mul]
      apply (sum_le_sum fun i _ => Nat.div_mul_le_self (rows G i).card L).trans
      apply (incidences a).trans
      rw [hp]
      unfold L
      exact le_of_eq (by ring)
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun i _ => card_image_le.trans (card_range (q i+1)).le)).trans
    simp [sum_add_distrib]
    omega
  let place (i : P) (h : H) : ↥bins := by
    refine ⟨(h,ix G h i / L),mem_biUnion.mpr ⟨h,mem_univ _,mem_image.mpr ⟨_,mem_range.mpr ?_,rfl⟩⟩⟩
    apply Nat.lt_succ_of_le
    apply Nat.div_le_div_right
    unfold ix
    split
    · exact (Fin.isLt _).le
    · exact Nat.zero_le _
  let dec : DecidableEq ↥bins := fun i j => Classical.propDecidable (i = j)
  let D := fun i => (G i).image (place i)
  refine ⟨↥bins,inferInstance,D,by simpa using n,fun i => card_image_le.trans (a i),?_,?_⟩
  · intro s ns
    let back := fun j : ↥bins => j.val.1
    have sub : hood G s ⊆ (hood D s).image back := by
      intro h mh
      obtain ⟨i,hi,v⟩ := mem_biUnion.mp mh
      exact mem_image.mpr ⟨place i h,mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ v⟩,rfl⟩
    exact (b s ns).trans ((card_le_card sub).trans card_image_le)
  · intro j
    let h := j.val.1
    have ok (i) (hi : i ∈ rows D j) : i ∈ rows G h ∧ ix G h i / L = j.val.2 := by
      have mem : j ∈ (G i).image (place i) := (mem_filter.mp hi).2
      obtain ⟨p,memP,e⟩ := mem_image.mp mem
      unfold h
      rw [← e]
      exact ⟨mem_filter.mpr ⟨mem_univ _,memP⟩,rfl⟩
    let tag (i : ↥(rows D j)) : Fin L := ⟨ix G h i % L,Nat.mod_lt _ pos⟩
    have inj : Function.Injective tag := by
      intro i k eq
      have hi := ok _ i.property
      have hk := ok _ k.property
      have z : ix G h i.val = ix G h k.val := by
        have m : ix G h i.val % L = ix G h k.val % L := congrArg Fin.val eq
        exact (Nat.mod_add_div _ L).symm.trans (by rw [m,hi.2,← hk.2,Nat.mod_add_div])
      rw [ix,ix,dite_eq_left hi.1,dite_eq_left hk.1] at z
      exact Subtype.ext (congrArg (fun j : ↥(rows G h) => j.val) ((rows G h).equivFin.injective (Fin.ext z)))
    simpa [L] using Fintype.card_le_of_injective tag inj

theorem obtain_graph (P : Type) [Fintype P] (m R t : ℕ) (pm : 0 < m) (pR : 0 < R)
    (lim : loss * R * t ≤ m) (hp : Fintype.card P = R*m) :
    ∃ (J : Type) (_ : Fintype J) (D : Graph P J), Fintype.card J ≤ 2*m ∧
      Sparse D ∧ Expands D t ∧ Thin D (6*R) := by
  obtain ⟨G,a,b⟩ := sample_exists m R t pm pR lim hp (Fintype.card_fin m)
  simpa only [Fintype.card_fin] using split_graph (R := R) (by rw [Fintype.card_fin,hp]) pR a b

end
end PlatosKey.Unique
