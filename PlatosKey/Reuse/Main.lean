module

public import PlatosKey.Reuse.PHP

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! The quantitative family and the negation of every polynomial bound.
N counts variables and strict clauses. A proof is charged only for distinct
learned clauses, including the empty clause. -/

def size {V : Type} [Fintype V] (Φ : Finset (Clause V)) := Fintype.card V + Φ.card

def PolyBound (d A r : ℕ) :=
  ∀ (V : Type) [Fintype V] (Φ : Finset (Clause V)), ¬Satisfiable Φ →
    ∃ B, Refutes Φ d B ∧ B.card ≤ A * (size Φ + 1)^r

theorem cubic (k : ℕ) (hk : 1 ≤ k) :
    PHP.bits (512*k) + 8*PHP.tests (512*k) + 1 ≤ 2^34 * k^3 := by
  have h (m : ℕ) (hm : 1 ≤ m) : PHP.bits m + 8*PHP.tests m + 1 ≤ 89*m^3 := by
    have a := Nat.pow_le_pow_right hm (by decide : 2 ≤ 3)
    have b := Nat.pow_le_pow_right hm (by decide : 1 ≤ 3)
    have c := Nat.pow_le_pow_right hm (by decide : 0 ≤ 3)
    calc
      _ = 8*m^3 + 26*m^2 + 35*m^1 + 20*m^0 := by unfold PHP.bits PHP.tests; ring
      _ ≤ 8*m^3 + 26*m^3 + 35*m^3 + 20*m^3 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 26 a))
          (Nat.mul_le_mul_left 35 b)) (Nat.mul_le_mul_left 20 c)
      _ = _ := by ring
  calc
    _ ≤ 89*(512*k)^3 := h _ (by omega)
    _ = (89*512^3)*k^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem family (d k : ℕ) (pos : 0 < k) (db : d ≤ 32*k) (cap : budget (d+d) ≤ 32*k) :
    ∃ Φ : Finset (Clause (PHP.Bit (512*k))), ¬Satisfiable Φ ∧
      k ≤ size Φ ∧ size Φ + 1 ≤ 2^34 * k^3 ∧ ∀ B, Refutes Φ d B → 2^k ≤ B.card := by
  obtain ⟨Φ,n,enc,no⟩ := PHP.instance_exists (512*k)
  refine ⟨Φ,no,?_,?_,?_⟩
  · rw [size,PHP.num_bits,PHP.bits,Nat.add_mul,Nat.one_mul]
    omega
  · rw [size,PHP.num_bits]
    exact (Nat.add_le_add (Nat.add_le_add le_rfl n) le_rfl).trans (cubic k pos)
  · let inst : Nonempty (PHP.Hole (512*k)) := ⟨⟨0,by omega⟩⟩
    intro B r
    exact exponential (b := 32*k) (by simp [PHP.Row]; omega) (by simp [PHP.Hole]; omega)
      (by omega) db cap le_rfl enc r

theorem growth (A r m : ℕ) : ∃ k, m < k ∧ A * (2^34 * k^3)^r < 2^k := by
  let t := m + A + 40*r + 1
  have tt : 1 ≤ t := by unfold t; omega
  have t2 : t < 2^t := Nat.lt_two_pow_self
  have sq : t*t < 2^(t+t) := by
    rw [pow_add]
    exact (Nat.mul_lt_mul_of_pos_right t2 tt).trans_le (Nat.mul_le_mul_left _ t2.le)
  have z : A + (34 + (t+t)*3)*r ≤ t*t := by
    have bt := Nat.mul_le_mul_left t (show A+40*r ≤ t from by unfold t; omega)
    have u := Nat.mul_le_mul_right A tt
    have v := Nat.mul_le_mul_right r tt
    simp only [Nat.one_mul] at u v
    rw [Nat.mul_add,show t*(40*r) = 40*(t*r) by ring] at bt
    rw [Nat.add_mul,show (t+t)*3*r = 6*(t*r) by ring]
    omega
  refine ⟨2^(t+t), ?_,?_⟩
  · have l := Nat.mul_le_mul_right t tt
    rw [one_mul] at l
    exact (show m ≤ t from by unfold t; omega).trans_lt (l.trans_lt sq)
  · calc
      _ ≤ 2^A * (2^34 * (2^(t+t))^3)^r := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2^(A + (34 + (t+t)*3)*r) := by rw [← pow_mul,← pow_add,← pow_mul,← pow_add]
      _ < _ := Nat.pow_lt_pow_right (by decide) (z.trans_lt sq)

theorem superpolynomial (d A r m : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)), ¬Satisfiable Φ ∧
      m < size Φ ∧ ∀ B, Refutes Φ d B → A * (size Φ + 1)^r < B.card := by
  obtain ⟨k,hk,g⟩ := growth A r (m+d+budget (d+d))
  obtain ⟨Φ,no,lo,hi,lb⟩ := family d k (by omega) (by omega) (by omega)
  exact ⟨_,inferInstance,Φ,no,by omega,fun B ref =>
    (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hi _)).trans_lt (g.trans_le (lb B ref))⟩

theorem no_polynomial : ¬ ∃ d A r : ℕ, PolyBound d A r := by
  rintro ⟨d,A,r,h⟩
  obtain ⟨V,inst,Φ,no,_,lb⟩ := superpolynomial d A r 0
  obtain ⟨B,ref,n⟩ := h V Φ no
  exact (lb B ref).not_ge n

end
end PlatosKey.Reuse
