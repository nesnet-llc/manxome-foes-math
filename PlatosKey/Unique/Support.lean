module

public import PlatosKey.Unique.Algebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A nonzero low-degree function on a binary linear code is nonzero often.
Translated copies span a space of dimension at most the number of local
pattern indicators. The coefficient field need not have characteristic two. -/

open Submodule
variable {P H K : Type} [Field K] [Fintype P] {d r : ℕ}

def twist (w x : Word P) : Word P := fun i => w i ^^ x i

def AdditiveSet (C : Finset (Word P)) :=
  ∀ w ∈ C, ∀ x ∈ C, twist w x ∈ C

def delta (K : Type) [Field K] (s : Finset P) (u : ↥s → Bool) (w : Word P) : K :=
  if (fun i : ↥s => w i.val) = u then 1 else 0

def charts (P K : Type) [Fintype P] [Field K] (d : ℕ) : Finset (Word P → K) :=
  ((univ : Finset P).powersetCard d).biUnion fun s => univ.image (delta K s)

theorem charts_card (P K : Type) [Fintype P] [Field K] (d : ℕ) :
    (charts P K d).card ≤ (Fintype.card P).choose d * 2^d := by
  apply card_biUnion_le.trans
  apply le_trans (b := ∑ _s ∈ (univ : Finset P).powersetCard d, 2^d)
  · apply sum_le_sum
    intro s hs
    exact card_image_le.trans (by simp [(mem_powersetCard.mp hs).2])
  simp

theorem low_span {f : Word P → K} (cap : d ≤ Fintype.card P) (a : Low d f) :
    f ∈ span K (↑(charts P K d) : Set (Word P → K)) := by
  unfold Low at a
  induction a with
  | zero => exact zero_mem _
  | plus _ _ l m => exact add_mem l m
  | @one t g onT ht =>
    obtain ⟨s,ts,_,ns⟩ := exists_subsuperset_card_eq (subset_univ t) ht (by simpa)
    let ext (u : ↥s → Bool) : Word P := fun i => if h : i ∈ s then u ⟨i,h⟩ else false
    have eq : g = ∑ u : ↥s → Bool, g (ext u) • delta K s u := by
      funext w
      let y := fun i : ↥s => w i.val
      rw [sum_apply,sum_eq_single_of_mem y (mem_univ _)]
      · have e : g w = g (ext y) := onT w _ fun i hi => by simp [ext,y,ts hi]
        simpa [delta,y] using e
      · intro u _ ne
        simp [delta,show (fun i : ↥s => w i.val) ≠ u from Ne.symm ne]
    rw [eq]
    apply sum_mem
    intro u _
    apply Submodule.smul_mem
    exact subset_span (show delta K s u ∈ charts P K d from mem_biUnion.mpr
      ⟨s,mem_powersetCard.mpr ⟨subset_univ _,ns⟩,mem_image_of_mem _ (mem_univ _)⟩)

theorem covering {C : Finset (Word P)} (closed : AdditiveSet C)
    {f : Word P → K} (h : f (fun _ => false) ≠ 0)
    (cap : d ≤ Fintype.card P) (a : Low d f) :
    C.card ≤ ((Fintype.card P).choose d * 2^d) * (C.filter (fun x => f x ≠ 0)).card := by
  let t := fun w : ↥C => fun x => f (twist w.val x)
  obtain ⟨I,j,hj,spanEq,ind⟩ := exists_linearIndependent' K t
  let fin : Fintype I := Fintype.ofInjective j hj
  have count : Fintype.card I ≤ (Fintype.card P).choose d * 2^d := by
    have sub : span K (Set.range (t ∘ j)) ≤ span K (↑(charts P K d) : Set (Word P → K)) := by
      rw [spanEq]
      apply span_le.mpr
      rintro _ ⟨w,rfl⟩
      apply low_span cap
      have u : LocalMap (twist w.val) 1 := by
        intro i
        exact ⟨{i},by simp,fun x y e => by simp [twist,e i (mem_singleton_self _)]⟩
      change Low d (f ∘ twist w.val)
      simpa only [one_mul] using u.low a
    rw [← finrank_span_eq_card ind]
    apply (Submodule.finrank_mono sub).trans
    apply (finrank_span_le_card (↑(charts P K d) : Set (Word P → K))).trans
    simpa using charts_card P K d
  let B := C.filter (fun x => f x ≠ 0)
  have cov : C ⊆ univ.biUnion (fun i => B.image (twist (j i).val)) := by
    intro x hx
    by_contra miss
    have vanish : ∀ v ∈ span K (Set.range (t ∘ j)), v x = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨i,rfl⟩ := hv
        apply Classical.byContradiction
        intro ne
        apply miss
        refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
          ⟨twist (j i).val x,mem_filter.mpr ⟨closed _ (j i).property _ hx,ne⟩,?_⟩⟩
        ext k
        simp [twist]
      | zero => rfl
      | add _ _ _ _ p q => simp [p,q]
      | smul _ _ _ p => simp [p]
    rw [spanEq] at vanish
    have z := vanish (t ⟨x,hx⟩) (subset_span (Set.mem_range_self _))
    change f (twist x x) = 0 at z
    rw [show twist x x = (fun _ => false) by ext i; simp [twist]] at z
    exact h z
  apply (card_le_card cov).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _i : I, B.card := sum_le_sum fun _ _ => card_image_le
    _ = Fintype.card I * B.card := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ count

/-- An additive test on the entire product which kills the row obstructions.
This same test is used for all shared words and all signal entries. -/
theorem functional [Fintype H] [Nonempty P] {G : Graph P H} (a : Sparse G)
    (b : Expands G (r+r)) :
    ∃ μ : (Choice P H → K) →ₗ[K] K, μ (fun _ => 1) ≠ 0 ∧
      ∀ f, Error G r r f → μ f = 0 := by
  let W : Submodule K (Choice P H → K) :=
    { carrier := {f | Error G r r f}
      zero_mem' := Waste.one (s := ∅) (by simp) Pieces.zero (fun _ _ => rfl)
      add_mem' := fun h k => Waste.add h k
      smul_mem' := by
        intro c f h
        exact Error.linear h (fun x => c*x) (mul_zero _) (mul_add _) }
  have out : (fun _ => (1 : K)) ∉ W :=
    fun h => one_ne_zero (Error.constant a b h)
  obtain ⟨μ,n,k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem out inferInstance
  refine ⟨μ,n,fun f hf => ?_⟩
  have z : μ f ∈ W.map μ := Submodule.mem_map_of_mem hf
  rw [k] at z
  exact z

end
end PlatosKey.Unique
