module

public import PlatosKey.Unique.Graph

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Elementary estimates, with integer arithmetic throughout. -/

theorem fac (s : ℕ) : s^s ≤ 16^s * s.factorial := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases hs : s ≤ 1
    · rcases (by omega : s = 0 ∨ s = 1) with rfl|rfl <;> decide
    let t := s / 2
    have ht : t < s := by unfold t; omega
    have n : s ≤ 4*t := by unfold t; omega
    have v : s ≤ 4*(t+1) := by omega
    have b : s + 2*t ≤ 2*s := by unfold t; omega
    calc
      _ = s^t * s^(s-t) := by rw [← pow_add, Nat.add_sub_of_le ht.le]
      _ ≤ (4*t)^t * (4*(t+1))^(s-t) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left n _) (Nat.pow_le_pow_left v _)
      _ = 4^s * (t^t * (t+1)^(s-t)) := by
        rw [mul_pow,mul_pow,mul_mul_mul_comm,← pow_add,Nat.add_sub_of_le ht.le]
      _ ≤ 4^s * ((16^t * t.factorial) * (t+1)^(s-t)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (ih t ht))
      _ = 4^(s+2*t) * (t.factorial * (t+1)^(s-t)) := by
        rw [pow_add,pow_mul,show (4:ℕ)^2 = 16 by decide]; ring
      _ ≤ 4^(2*s) * s.factorial := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) b)
        simpa [Nat.add_sub_of_le ht.le] using
          (Nat.factorial_mul_pow_le_factorial (m := t) (n := s-t))
      _ = _ := by rw [pow_mul,show (4:ℕ)^2 = 16 by decide]

theorem choose_bound (n s : ℕ) : n.choose s * s^s ≤ (16*n)^s := by
  calc
    _ ≤ n.choose s * (16^s * s.factorial) := Nat.mul_le_mul_left _ (fac _)
    _ = 16^s * n.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ 16^s * n^s := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ = _ := (mul_pow _ _ _).symm

def loss := 2 * 16^5 * 4^6

/-- Union bound for a single set size, scaled by 2^s. -/
theorem tail (m R s : ℕ) (h : loss * R * s ≤ m) (ns : s ≤ R*m) :
    2^s * ((R*m).choose s * m.choose (4*s) * (((4*s)^6)^s * (m^6)^(R*m-s))) ≤
      (m^6)^(R*m) := by
  have pair : ((R*m).choose s * m.choose (4*s)) * (s^5)^s ≤
      (16*(R*m) * (16*m)^4)^s := by
    calc
      _ = ((R*m).choose s * s^s) * (m.choose (4*s) * s^(4*s)) := by
        rw [← mul_mul_mul_comm,← pow_add,← pow_mul,show 5*s=s+4*s by omega]
      _ ≤ (16*(R*m))^s * (16*m)^(4*s) := Nat.mul_le_mul (choose_bound _ _)
        ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : s ≤ 4*s) _)).trans (choose_bound _ _))
      _ = _ := by rw [mul_pow (16*(R*m)) ((16*m)^4),pow_mul]
  have factor : 2^s * (((R*m).choose s * m.choose (4*s)) * ((4*s)^6)^s) ≤ (m^6)^s := by
    have b : (16*(R*m) * (16*m)^4) * (2*4^6*s) ≤ m^6 := by
      calc
        _ = (loss*R*s)*m^5 := by unfold loss; ring
        _ ≤ m*m^5 := Nat.mul_le_mul_right _ h
        _ = m^6 := by ring
    calc
      _ = (((R*m).choose s * m.choose (4*s)) * (s^5)^s) * (2*4^6*s)^s := by
        rw [mul_assoc _ ((s^5)^s),← mul_pow,show s^5*(2*4^6*s)=2*(4*s)^6 by ring,mul_pow 2]
        ring
      _ ≤ (16*(R*m) * (16*m)^4)^s * (2*4^6*s)^s := Nat.mul_le_mul_right _ pair
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left b _
  rw [← mul_assoc ((R*m).choose s * m.choose (4*s)),← mul_assoc (2^s)]
  exact (Nat.mul_le_mul_right _ factor).trans (by rw [← pow_add,Nat.add_sub_of_le ns])

theorem geometric (f : ℕ → ℕ) (t M : ℕ) (pos : 0 < M)
    (h : ∀ s, 1 ≤ s → s ≤ t → 2^s * f s ≤ M) :
    ∑ i ∈ range t, f (i+1) < M := by
  suffices 2^t * (∑ i ∈ range t, f (i+1)) + M ≤ 2^t * M from
    Nat.lt_of_mul_lt_mul_left (by omega : 2^t * (∑ i ∈ range t, f (i+1)) < 2^t * M)
  induction t with
  | zero => simp
  | succ t ih =>
    specialize ih (fun i a b => h i a (by omega))
    have z := h (t+1) (by omega) le_rfl
    rw [sum_range_succ,Nat.mul_add]
    rw [pow_succ',Nat.mul_assoc] at z
    simp only [pow_succ',Nat.mul_assoc]
    omega

end
end PlatosKey.Unique
