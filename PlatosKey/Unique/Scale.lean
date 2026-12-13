module

public import PlatosKey.Unique.Compile

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Explicit constants. All powers in the exponents have fixed exponents.
Never construct a graph by enumeration in the kernel. -/
def lengthAt (k : ℕ) := 2^128*k

theorem entropy (k : ℕ) (hk : 0 < k) :
    (lengthAt k).choose (64*k) * 2^(64*k) ≤ 2^(127*(64*k)) := by
  let t := 64*k
  have pt : 0 < t := by unfold t; omega
  have eq : 16 * lengthAt k * 2 = 2^127 * t := by unfold lengthAt t; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos pt t)
  calc
    _ = (lengthAt k).choose t * t^t * 2^t := by unfold t; ring
    _ ≤ (16 * lengthAt k)^t * 2^t := Nat.mul_le_mul_right _ (choose_bound _ _)
    _ = _ := by rw [← mul_pow,eq,mul_pow,← pow_mul]

theorem many (k q a c : ℕ) (hk : 0 < k) (nq : q ≤ 2^126*k)
    (hc : 2^lengthAt k ≤ 2^q * c)
    (u : c ≤ ((lengthAt k).choose (64*k)*2^(64*k)) * a) :
    2^(lengthAt k / 2) < a := by
  by_contra! e
  have b := hc.trans (Nat.mul_le_mul_left _
    (u.trans (Nat.mul_le_mul (entropy k hk) e)))
  rw [← pow_add,← pow_add] at b
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) (by unfold lengthAt; omega)).not_ge b

namespace Net
variable {P Q H : Type} [Fintype P] [Fintype Q] [Fintype H]
  (A : Graph P Q) (G : Graph P H)

omit [Fintype H] in
theorem size (a : Thin A 48) (b : Sparse G) :
    Fintype.card P ≤ Fintype.card (V A G) ∧
    Fintype.card (V A G) ≤ Fintype.card P + (Fintype.card P*6 +
      (Fintype.card P*2^6 + Fintype.card Q*2^48)) := by
  simp only [V,Pack,Fintype.card_sum,Fintype.card_sigma,Fintype.card_finset,Fintype.card_coe]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left ?_ _⟩
  apply Nat.add_le_add
  · simpa using sum_le_sum (s := univ) (fun i _ => b i)
  apply Nat.add_le_add
  · simpa using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_right
      (by decide : 0 < 2) (b i))
  · simpa using sum_le_sum (s := univ) (fun i _ => Nat.pow_le_pow_right
      (by decide : 0 < 2) (a i))
end Net

end
end PlatosKey.Unique
