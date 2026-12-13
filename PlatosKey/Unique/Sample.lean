module

public import PlatosKey.Unique.Bounds

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Existence by finite counting. Each putative row has six independent
slots. Bad outcomes are covered by the row set and a small neighbour set. -/
variable {P H : Type} [Fintype P] [Fintype H]

abbrev Sample (P H : Type) := P → Fin 6 → H
def graph (a : Sample P H) : Graph P H := fun i => univ.image (a i)

def confined (U : Finset P) (T : Finset H) :=
  univ.filter (fun a : Sample P H => ∀ i ∈ U, ∀ j, a i j ∈ T)

theorem mass (U : Finset P) (T : Finset H) :
    (confined U T).card ≤ (T.card^6)^U.card * (Fintype.card H ^ 6)^(Fintype.card P-U.card) := by
  let ev : ↥(confined U T) → (↥U → Fin 6 → ↥T) × ({i // i ∉ U} → Fin 6 → H) :=
    fun a => (fun i j => ⟨a.val i j,(mem_filter.mp a.property).2 i i.property j⟩, fun i => a.val i)
  have inj : Function.Injective ev := by
    intro a b h
    apply Subtype.ext
    funext i j
    by_cases e : i ∈ U
    · exact congrArg Subtype.val (congrFun (congrFun (congrArg Prod.fst h) ⟨i,e⟩) j)
    · exact congrFun (congrFun (congrArg Prod.snd h) ⟨i,e⟩) j
  have bound := Fintype.card_le_of_injective ev inj
  simpa [Fintype.card_fun,Fintype.card_subtype_compl] using bound

def leaks (P H : Type) [Fintype P] [Fintype H] (s : ℕ) :=
  ((univ : Finset P).powersetCard s).biUnion fun U =>
    ((univ : Finset H).powersetCard (4*s)).biUnion fun T => confined U T

theorem leak_bound (s : ℕ) :
    (leaks P H s).card ≤ (Fintype.card P).choose s * (Fintype.card H).choose (4*s) *
      (((4*s)^6)^s * (Fintype.card H^6)^(Fintype.card P - s)) := by
  let A := (univ : Finset P).powersetCard s
  let B := (univ : Finset H).powersetCard (4*s)
  let M := ((4*s)^6)^s * (Fintype.card H^6)^(Fintype.card P - s)
  have b (U) (hu : U ∈ A) : (B.biUnion fun T => confined U T).card ≤ B.card * M := by
    apply card_biUnion_le.trans
    rw [← sum_const_nat (s := B) (f := fun _ => M) (m := M) (by intros; rfl)]
    apply sum_le_sum
    intro T ht
    simpa only [(mem_powersetCard.mp hu).2,(mem_powersetCard.mp ht).2,M] using mass U T
  apply card_biUnion_le.trans
  exact (sum_le_sum b).trans (by simp [A,B,M,Nat.mul_assoc])

theorem sample_exists (m R t : ℕ) (pm : 0 < m) (pR : 0 < R)
    (lim : loss * R * t ≤ m) (hp : Fintype.card P = R*m) (hh : Fintype.card H = m) :
    ∃ G : Graph P H, Sparse G ∧ Expands G t := by
  let X := P
  let Y := H
  let bad := (range t).biUnion fun i => leaks X Y (i+1)
  have n : 4*t ≤ m := by
    apply le_trans _ lim
    exact Nat.mul_le_mul_right _ ((show 4 ≤ loss by unfold loss; decide).trans
      (Nat.le_mul_of_pos_right _ pR))
  have less : bad.card < (univ : Finset (Sample X Y)).card := by
    rw [card_univ,show Fintype.card (Sample X Y) = (m^6)^(R*m) by simp [Sample,X,Y,hp,hh]]
    apply lt_of_le_of_lt card_biUnion_le
    apply geometric (fun i => (leaks X Y i).card) _ _ (Nat.pow_pos (Nat.pow_pos pm))
    intro s _ st
    have h := leak_bound (P := X) (H := Y) s
    simp only [X,Y,hp,hh] at h
    apply (Nat.mul_le_mul_left _ h).trans
    exact tail _ _ _ ((Nat.mul_le_mul_left _ st).trans lim)
      ((show s ≤ m by omega).trans (Nat.le_mul_of_pos_left _ pR))
  obtain ⟨a,_,ok⟩ := not_subset.mp (show ¬ (univ : Finset (Sample X Y)) ⊆ bad from
    fun sub => less.not_ge (card_le_card sub))
  refine ⟨graph a,fun i => card_image_le.trans (by simp),?_⟩
  intro U hu
  by_contra! no
  have p : 0 < U.card := by omega
  obtain ⟨T,sub,_,ct⟩ := exists_subsuperset_card_eq (subset_univ (hood (graph a) U))
    no.le (by rw [card_univ,hh]; omega)
  apply ok
  refine mem_biUnion.mpr ⟨U.card-1,mem_range.mpr (by omega),?_⟩
  rw [Nat.sub_add_cancel p]
  refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨subset_univ _,ct⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
  exact fun i hi j => sub (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩)

def rows (G : Graph P H) (h : H) := univ.filter (fun i => h ∈ G i)
def Thin (G : Graph P H) (L : ℕ) := ∀ h, (rows G h).card ≤ L

end
end PlatosKey.Unique
