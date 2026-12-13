module

public import PlatosKey.Reuse.Core

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Double counting and a greedy partial matching. We count distinct learned
blocks, regardless of the length of their derivations or their fan-out. -/
variable {P H V : Type} [Fintype P] [Fintype H] {b d : ℕ}
  {Φ : Finset (Clause V)} {B : Finset (Block V)} {c : Block V}
  {U : Finset P} {a : P → H} {e : View V P H}

theorem tally {X : Type} (S : Finset X) (p : X → Prop) [DecidablePred p] :
    (S.filter p).card = ∑ i ∈ S, if p i then 1 else 0 := by
  rw [← sum_filter, sum_const_nat (m := 1) (by intros; rfl), mul_one]

theorem incidence (hp : Fintype.card P = 16*b+1) (hh : Fintype.card H = 16*b)
    (pos : 0 < b) (le : U.card ≤ b) (a : P → H)
    (ne : B.Nonempty) (wide : ∀ c ∈ B, 4*b ≤ (heavy e b c).card) :
    ∃ i ∉ U, ∃ j ∉ U.image a, B.card ≤ 32 * (B.filter fun c => j ∈ ways e c i).card := by
  let I := univ \ U
  let J := univ \ U.image a
  let w := fun i j c => if j ∈ ways e c i then 1 else (0 : ℕ)
  have gain (c) (h : c ∈ B) : (3*b)*(3*b) ≤ ∑ i ∈ I, ∑ j ∈ J, w i j c := by
    let S := heavy e b c \ U
    have ns : 3*b ≤ S.card := by
      have z := wide _ h
      apply le_trans _ (le_card_sdiff _ _)
      omega
    calc
      _ ≤ S.card*(3*b) := Nat.mul_le_mul_right _ ns
      _ = ∑ _i ∈ S, 3*b := (sum_const_nat (by intros; rfl)).symm
      _ ≤ ∑ i ∈ S, ∑ j ∈ J, w i j c := by
        apply sum_le_sum
        intro i hi
        have u := (mem_filter.mp (mem_sdiff.mp hi).1).2
        have r : (U.image a).card ≤ b := card_image_le.trans le
        have z : J.filter (fun j => j ∈ ways e c i) = ways e c i \ U.image a := by
          ext j; simp [J,and_comm]
        unfold w
        rw [← tally J (fun j => j ∈ ways e c i),z]
        apply le_trans _ (le_card_sdiff _ _)
        omega
      _ ≤ _ := sum_le_sum_of_subset (fun i hi => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)
  let m := fun i j => (B.filter fun c => j ∈ ways e c i).card
  have total : B.card * (3*b*(3*b)) ≤ ∑ i ∈ I, ∑ j ∈ J, m i j := by
    calc
      _ = ∑ _c ∈ B, 3*b*(3*b) := (sum_const_nat (by intros; rfl)).symm
      _ ≤ ∑ c ∈ B, ∑ i ∈ I, ∑ j ∈ J, w i j c := sum_le_sum gain
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        exact sum_congr rfl fun j _ => (tally B (fun c => j ∈ ways e c i)).symm
  by_contra! no
  have upper : 32 * (∑ i ∈ I, ∑ j ∈ J, m i j) ≤ (17*b)*(16*b)*B.card := by
    simp only [mul_sum]
    have ni : I.card ≤ 17*b := (card_le_univ _).trans (by omega)
    have nj : J.card ≤ 16*b := (card_le_univ _).trans hh.le
    calc
      _ ≤ ∑ _i ∈ I, ∑ _j ∈ J, B.card := by
        apply sum_le_sum
        intro i hi
        apply sum_le_sum
        intro j hj
        exact (no i (mem_sdiff.mp hi).2 j (mem_sdiff.mp hj).2).le
      _ = I.card*J.card*B.card := by simp [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul ni nj)
  apply (lt_of_lt_of_le _ ((Nat.mul_le_mul_left 32 total).trans upper)).false
  calc
    _ = 272 * (b*b*B.card) := by ring
    _ < 288 * (b*b*B.card) := Nat.mul_lt_mul_of_pos_right (by decide)
        (Nat.mul_pos (Nat.mul_pos pos pos) (card_pos.mpr ne))
    _ = _ := by ring

def live (e : View V P H) (b : ℕ) (B : Finset (Block V)) (U : Finset P) (a : P → H) :=
  B.filter fun c => 4*b ≤ (heavy e b c).card ∧ ¬ Killed e U a c

theorem count (hp : Fintype.card P = 16*b+1) (hh : Fintype.card H = 16*b)
    (pos : 0 < b)
    (always : ∀ U : Finset P, U.card ≤ b → ∀ a : P → H, Set.InjOn a ↑U →
      (live e b B U a).Nonempty)
    (r : ℕ) (small : U.card + r ≤ b) (inj : Set.InjOn a ↑U) :
    32^r ≤ 31^r * (live e b B U a).card := by
  induction r generalizing U a with
  | zero => simpa using card_pos.mpr (always _ (by omega) _ inj)
  | succ r ih =>
    let A := live e b B U a
    have le : U.card ≤ b := by omega
    obtain ⟨i,hi,j,hj,hit⟩ := incidence (e := e) hp hh pos le a (always _ le _ inj)
      (fun _ h => (mem_filter.mp h).2.1)
    let x := fixAt i j a
    have xi : x i = j := by simp [x,fixAt]
    have old (p) (h : p ∈ U) : x p = a p := ite_eq_right (show p ≠ i from fun e => hi (e ▸ h))
    have new : Set.InjOn x ↑(insert i U) := by
      intro p h q k eq
      rcases mem_insert.mp h with rfl | u <;> rcases mem_insert.mp k with rfl | v
      · rfl
      · exact False.elim (hj (mem_image.mpr ⟨q,v,(old q v).symm.trans (eq.symm.trans xi)⟩))
      · exact False.elim (hj (mem_image.mpr ⟨p,u,(old p u).symm.trans (eq.trans xi)⟩))
      · exact inj u v ((old p u).symm.trans (eq.trans (old q v)))
    let C := live e b B (insert i U) x
    have sub : C ⊆ A.filter (fun c => j ∉ ways e c i) := by
      intro c hc
      obtain ⟨h,w,n⟩ := mem_filter.mp hc
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,w,?_⟩,?_⟩
      · rintro ⟨p,hp,hc⟩
        exact n ⟨p,mem_insert_of_mem hp,(old p hp).symm ▸ hc⟩
      · intro m
        exact n ⟨i,mem_insert_self ..,xi.symm ▸ m⟩
    have ratio : 32*C.card ≤ 31*A.card := by
      change A.card ≤ 32 * (A.filter fun c => j ∈ ways e c i).card at hit
      have add := card_filter_add_card_filter_not (s := A) (p := fun c => j ∈ ways e c i)
      have h := card_le_card sub
      omega
    have lower := ih (U := insert i U) (by rw [card_insert_of_notMem hi]; omega) new
    calc
      32^(r+1) = 32 * 32^r := by ring
      _ ≤ 32 * (31^r * C.card) := Nat.mul_le_mul_left 32 lower
      _ = 31^r * (32*C.card) := by ring
      _ ≤ 31^r * (31*A.card) := Nat.mul_le_mul_left _ ratio
      _ = 31^(r+1) * A.card := by ring

theorem exponential [Nonempty H] {k : ℕ} (hp : Fintype.card P = 16*b+1)
    (hh : Fintype.card H = 16*b) (pos : 0 < b) (db : d ≤ b)
    (cap : budget (d+d) ≤ b) (kb : 32*k ≤ b) (enc : Encodes Φ e)
    (ref : Refutes Φ d B) : 2^k ≤ B.card := by
  have always (U : Finset P) (le : U.card ≤ b) (x : P → H) (inj : Set.InjOn x ↑U) :
      (live e b B U x).Nonempty := by
    obtain ⟨c,h,v⟩ := bottleneck hh db cap pos le inj enc ref
    exact ⟨c,mem_filter.mpr ⟨h,v⟩⟩
  have low := count hp hh pos always (32*k) (U := ∅) (a := fun _ => Classical.arbitrary H)
    (by simpa using kb) (by simp)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 31^(32*k) from Nat.pow_pos (by decide))
  calc
    _ = (31^32*2)^k := by rw [mul_pow, pow_mul]
    _ ≤ (32^32)^k := Nat.pow_le_pow_left (by decide) _
    _ = 32^(32*k) := (pow_mul _ _ _).symm
    _ ≤ _ := low.trans (Nat.mul_le_mul_left _ (card_filter_le ..))

end
end PlatosKey.Reuse
