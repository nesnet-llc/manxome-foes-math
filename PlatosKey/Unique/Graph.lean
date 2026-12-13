module

public import PlatosKey.Reuse.Project
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A closed set has no private neighbour outside the observed holes. -/
variable {P H : Type}

abbrev Graph (P H : Type) := P → Finset H
def hood (G : Graph P H) (s : Finset P) := s.biUnion G

def Closed (G : Graph P H) (T : Finset H) (s : Finset P) :=
  ∀ i ∈ s, ∀ h ∈ G i, h ∉ T → ∃ j ∈ s, j ≠ i ∧ h ∈ G j

def Expands (G : Graph P H) (r : ℕ) :=
  ∀ s : Finset P, s.card ≤ r → 4*s.card ≤ (hood G s).card

def Sparse (G : Graph P H) := ∀ i, (G i).card ≤ 6

variable {G : Graph P H} {s t : Finset P} {T : Finset H} {r : ℕ}

theorem Closed.union (a : Closed G T s) (b : Closed G T t) : Closed G T (s ∪ t) := by
  unfold Closed at *
  simp only [mem_union]
  grind

theorem boundary (small : Sparse G) (ex : Expands G r) (n : s.card ≤ r) (a : Closed G T s) :
    2*s.card ≤ T.card := by
  let N := hood G s
  let cnt := fun h => (s.filter fun i => h ∈ G i).card
  have full : ∑ h ∈ N, cnt h ≤ s.card*6 := by
    have identity (U : Finset H) (i : P) :
        (∑ h ∈ U, if h ∈ G i then 1 else (0 : ℕ)) ≤ 6 := by
      rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), mul_one]
      exact (card_le_card (show U.filter (fun h => h ∈ G i) ⊆ G i from
        fun _ h => (mem_filter.mp h).2)).trans (small _)
    calc
      _ = ∑ h ∈ N, ∑ i ∈ s, if h ∈ G i then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro h _
        rw [← sum_filter,sum_const_nat (m := 1) (by intros; rfl),mul_one]
      _ = _ := sum_comm
      _ ≤ ∑ _i ∈ s, 6 := sum_le_sum fun i _ => identity N i
      _ = _ := sum_const_nat (by intros; rfl)
  have low : N.card*2 ≤ (∑ h ∈ N, cnt h) + T.card := by
    have extra : (∑ h ∈ N, if h ∈ T then 1 else (0 : ℕ)) ≤ T.card := by
      rw [← sum_filter,sum_const_nat (m := 1) (by intros; rfl),mul_one]
      exact card_le_card fun _ h => (mem_filter.mp h).2
    apply le_trans _ (Nat.add_le_add le_rfl extra)
    rw [← sum_add_distrib,← sum_const_nat (s := N) (f := fun _ => 2) (m := 2) (by intros; rfl)]
    apply sum_le_sum
    intro h hh
    obtain ⟨i,hi,ih⟩ := mem_biUnion.mp hh
    have mem : i ∈ s.filter (fun i => h ∈ G i) := mem_filter.mpr ⟨hi,ih⟩
    by_cases th : h ∈ T
    · have z : 0 < cnt h := card_pos.mpr ⟨i,mem⟩
      rw [ite_eq_left th]; omega
    obtain ⟨j,hj,ne,jh⟩ := a i hi h ih th
    have sub : ({j,i} : Finset P) ⊆ s.filter (fun i => h ∈ G i) :=
      insert_subset (mem_filter.mpr ⟨hj,jh⟩) (singleton_subset_iff.mpr mem)
    have l : 2 ≤ cnt h := by simpa [ne,cnt] using card_le_card sub
    exact l.trans (Nat.le_add_right _ _)
  have cap : 4*s.card ≤ N.card := ex _ n
  omega

theorem closure [Fintype P] (small : Sparse G) (ex : Expands G (r+r)) (h : T.card ≤ r) :
    ∃ S : Finset P, S.card ≤ r ∧ Closed G T S ∧
      ∀ s : Finset P, s.card ≤ r → Closed G T s → s ⊆ S := by
  let family := univ.filter (fun s : Finset P => s.card ≤ r ∧ Closed G T s)
  have ne : family.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [Closed]⟩⟩
  obtain ⟨S,hS,maxS⟩ := exists_max_image family Finset.card ne
  obtain ⟨n,c⟩ := (mem_filter.mp hS).2
  refine ⟨S,n,c,fun s sn cs => ?_⟩
  have u := c.union cs
  have b := boundary small ex ((card_union_le _ _).trans (Nat.add_le_add n sn)) u
  have z : S ∪ s ∈ family := mem_filter.mpr ⟨mem_univ _,by omega,u⟩
  exact subset_union_right.trans (eq_of_subset_of_card_le subset_union_left (maxS _ z)).symm.subset

abbrev Choice (P H : Type) := H → P
def Covers (G : Graph P H) (s : Finset P) (x : Choice P H) :=
  ∀ i ∈ s, ∃ h ∈ G i, x h = i

def Vanish {K : Type} [Zero K] (G : Graph P H) (s : Finset P) (f : Choice P H → K) :=
  ∀ x, Covers G s x → f x = 0

theorem Covers.sub {x : Choice P H} (a : Covers G s x) (u : t ⊆ s) : Covers G t x :=
  fun i hi => a i (u hi)

/-- Peeling resets private holes, so any word satisfying the closure can be
changed outside the observation to satisfy the specified row set. -/
theorem peel (S : Finset P) (big : ∀ t : Finset P, t.card ≤ r → Closed G T t → t ⊆ S)
    (n : s.card ≤ r) :
    ∃ σ : Choice P H → Choice P H,
      (∀ x i, i ∈ T → σ x i = x i) ∧
      (∀ x y i, x i = y i → σ x i = σ y i) ∧
      (∀ x, Covers G S x → Covers G s (σ x)) ∧
      ∀ x, Covers G s x → Covers G s (σ x) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases b : Closed G T s
    · exact ⟨id,fun _ _ _ => rfl,fun _ _ _ e => e,fun _ hx => hx.sub (big s n b),fun _ hx => hx⟩
    unfold Closed at b
    push Not at b
    obtain ⟨i,hi,h,mh,th,alone⟩ := b
    obtain ⟨σ,keep,point,cov,same⟩ := ih _ (erase_ssubset hi) (card_erase_le.trans n)
    have put (x) (hx : Covers G (s.erase i) x) : Covers G s (fixAt h i x) := by
      intro j hj
      by_cases e : j = i
      · subst j; exact ⟨h,mh,by simp [fixAt]⟩
      obtain ⟨k,hk,v⟩ := hx j (mem_erase.mpr ⟨e,hj⟩)
      have kh : k ≠ h := fun q => alone j hj e (q ▸ hk)
      exact ⟨k,hk,by simpa [fixAt,kh] using v⟩
    refine ⟨fun x => fixAt h i (σ x),?_,?_,fun x hx => put _ (cov x hx),
      fun x hx => put _ (same x (hx.sub (erase_subset ..)))⟩
    · intro x j hj
      simp [fixAt,show j ≠ h from fun e => th (e ▸ hj),keep x j hj]
    · intro x y j e
      simp [fixAt,point x y j e]


end
end PlatosKey.Unique
