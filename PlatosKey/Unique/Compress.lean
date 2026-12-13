module

public import PlatosKey.Unique.Family

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A separating eigenvalue list gives more than a size obstruction.
Compress the signal *functions*, keeping their values on the entire
physical cube. The smaller equations are literally original equations at
the retained rows. This step requires no new inference rule. -/
open Submodule
variable {P V I T K J : Type} [Field K] [Fintype I] {d k : ℕ}
  {Φ : Finset (Clause V)} {sel : P → V} {plant : Word V}
  {M : T → I → I → K} {e : Word P → T → K} {f : I → Word V → K}

theorem reduce_signal [Fintype J] (b : J → I) (A : I → J → K)
    (rep : ∀ i, ∑ j, A i j • (f ∘ b) j = f i)
    (h : Signal Φ sel plant d (pencil M e) f) :
    Signal Φ sel plant d
      (pencil (fun t j l => ∑ i, M t (b j) i * A i l) e) (f ∘ b) := by
  have eval (w) (i) : ∑ j, A i j * f (b j) w = f i w := by
    simpa [sum_apply] using congrFun (rep i) w
  obtain ⟨lo,⟨i,hi⟩,eq⟩ := h
  refine ⟨fun j => lo (b j),?_,?_⟩
  · by_contra! z
    apply hi
    rw [← eval]
    exact sum_eq_zero fun j _ => mul_eq_zero_of_right _ (z j)
  · rintro ⟨t,j⟩
    have same : (fun w => ∑ l, pencil (fun t j l => ∑ i, M t (b j) i * A i l) e
        (w ∘ sel) (t,j) l * (f ∘ b) l w) =
        (fun w => ∑ i, pencil M e (w ∘ sel) (t,b j) i * f i w) := by
      funext w
      simp only [pencil,Function.comp_apply,sub_mul,sum_sub_distrib,ite_mul,
        zero_mul,sum_ite_eq',mem_univ,ite_true,sum_mul,mul_assoc]
      rw [sum_comm]
      simp_rw [← mul_sum,eval]
    rw [same]
    exact eq (t,b j)

theorem compress [Fintype V] (cap : d ≤ k) (room : k ≤ Fintype.card V)
    (h : Signal Φ sel plant d (pencil M e) f) :
    ∃ (L : Type) (_ : Fintype L) (N : T → L → L → K) (g : L → Word V → K),
      Fintype.card L ≤ (Fintype.card V).choose k * 2^k ∧
      Signal Φ sel plant d (pencil N e) g := by
  obtain ⟨L,b,inj,sp,ind⟩ := exists_linearIndependent' K f
  let fin : Fintype L := Fintype.ofInjective b inj
  have rep (i) : ∃ a : L → K, ∑ j, a j • (f ∘ b) j = f i := by
    apply (mem_span_range_iff_exists_fun K).mp
    rw [sp]
    exact subset_span (Set.mem_range_self _)
  choose A ha using rep
  refine ⟨L,fin,_,_,?_,reduce_signal b A ha h⟩
  have sub : span K (Set.range (f ∘ b)) ≤ span K (↑(charts V K k) : Set (Word V → K)) := by
    rw [sp]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact low_span room ((h.1 i).map (fun _ _ q n => .one q (n.trans cap)))
  rw [← finrank_span_eq_card ind]
  apply (Submodule.finrank_mono sub).trans
  apply (finrank_span_le_card (↑(charts V K k) : Set (Word V → K))).trans
  simpa using charts_card V K k

theorem rank_limit (N n : ℕ) (big : 2^128 ≤ n) (size : N ≤ 2^53*n) :
    N.choose (n/2^128) * 2^(n/2^128) ≤ 2^(n/3) := by
  let t := n/2^128
  have pt : 0 < t := by unfold t; omega
  have u : 16*N*2 ≤ 2^187*t := by unfold t; omega
  have v : 187*t ≤ n/3 := by unfold t; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pt t)
  calc
    _ = N.choose t * t^t * 2^t := by unfold t; ring
    _ ≤ (16*N)^t * 2^t := Nat.mul_le_mul_right _ (choose_bound _ _)
    _ = (16*N*2)^t := (mul_pow _ _ _).symm
    _ ≤ (2^187*t)^t := Nat.pow_le_pow_left u _
    _ ≤ _ := by
      rw [mul_pow,← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) v)

theorem impossible [Fintype V] [Fintype P] {n m : ℕ}
    (big : 2^128 ≤ n) (room : n ≤ Fintype.card V) (size : Fintype.card V ≤ 2^53*n)
    (exp : n/3 ≤ m) (cap : d ≤ n/2^128)
    (h : ∀ (L U : Type) [Fintype L] (B : Word P → U → L → K) (g : L → Word V → K),
      Signal Φ sel plant d B g → 2^m < (univ.filter (Accepts B)).card)
    (sep : Function.Injective e) : ¬ Signal Φ sel plant d (pencil M e) f := by
  intro cert
  obtain ⟨L,fin,N,g,c,s⟩ := compress cap (by omega) cert
  have eq := (h L _ _ _ s).trans_le (dimension N e sep)
  exact eq.not_ge (c.trans ((rank_limit _ _ big size).trans (Nat.pow_le_pow_right (by decide) exp)))

end
end PlatosKey.Unique
