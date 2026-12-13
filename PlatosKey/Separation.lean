module

public import PlatosKey.Compiler
public import PlatosKey.Trim
public import PlatosKey.Span
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Prime.Infinite

@[expose] public section

namespace PlatosKey
open Finset

/-! # Prime-square separation on strict Boolean 3-CNF

All size bounds count the complete final variable type. No graph, encoding,
finite enumeration, or existence of a local law is assumed by the main theorem.
-/

def digits (p : ℕ) := Nat.log 2 (2*p^2) + 1

def clauseBound (p : ℕ) :=
  8 * Compiler.tables (p-1+p) (p-1) (digits p)

theorem charge_nonzero {p : ℕ} (hp : p.Prime) : (p : ZMod (p^2)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have hlt : p < p^2 := by
    rw [pow_two]
    simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
  exact (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hp.pos h)

/-- For every prime p ≥ 5 a *single* strict 3-CNF has a constant-weight
refutation modulo p². It survives arbitrarily many rounds of field-local
reasoning up to 2d+2 < p, but a single round at 3p suffices. -/
theorem primeSquare {p : ℕ} (hp : p.Prime) (large : 5 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)),
      Fintype.card V ≤ 3 * clauseBound p ∧
      Φ.card ≤ clauseBound p ∧
      ¬Satisfiable Φ ∧
      Weighted Φ (fun _ => (p : ZMod (p^2))) ∧
      (∀ d : ℕ, 2*d + 2 < p → ¬Refutes Φ d) ∧
      (∀ w, Banned Φ (3*p) 1 ∅ w) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let I := Fin (p-1+p)
  let J := Fin (p-1)
  have : Nonempty I := ⟨⟨0, by omega⟩⟩
  have hi : Fintype.card I = Fintype.card J + p := by simp [I,J]
  have hj : Fintype.card J + 1 = p := by simp [J]; omega
  have bound : 2*p^2 ≤ 2^digits p :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2*p^2)).le
  obtain ⟨Ψ, count, legal, weights⟩ :=
    Compiler.compile (I := I) (J := J) (M := p^2) (digits p) bound
  have size : Ψ.card ≤ clauseBound p := by simpa [I,J,clauseBound] using count
  have value : (Fintype.card I : ZMod (p^2)) - Fintype.card J = p := by
    rw [hi, Nat.cast_add, add_sub_cancel_left]
  rw [value] at weights
  obtain ⟨e⟩ := Compiler.encode legal
  obtain ⟨E⟩ := trim_encoding e
  have cert := trim_weighted weights
  refine ⟨active Ψ, inferInstance, trim Ψ, ?_, (trim_bound Ψ).trans size,
    Weighted.unsat (charge_nonzero hp) cert, cert, ?_, Upper.one_round cert⟩
  · rw [Fintype.card_coe]
    have := active_bound Ψ
    omega
  · intro d hd
    exact field_barrier hp hi hj (by omega) E

/-- The proposed completeness of *any fixed* support cutoff is false. -/
theorem no_fixed_cutoff (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)), ¬Satisfiable Φ ∧ ¬Refutes Φ d := by
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (2*d+5)
  obtain ⟨V, inst, Φ, _, _, unsat, _, hard, _⟩ := primeSquare hp (by omega)
  exact ⟨V, inst, Φ, unsat, hard d (by omega)⟩

namespace Span

/-- Explicitly recover the support cutoff in PRIME_SQUARE.md. -/
theorem note {p : ℕ} (hp : p.Prime) (large : 5 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)),
      Fintype.card V ≤ 3 * clauseBound p ∧ Φ.card ≤ clauseBound p ∧
      ¬Satisfiable Φ ∧ Weighted Φ (fun _ => (p : ZMod (p^2))) ∧
      ¬Refutes Φ (p/100) ∧ (∀ d, 2*d+2 < p → ¬Refutes Φ d) ∧
      (∀ w, Ban Φ (3*p) 1 ∅ w) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨V, inst, Φ, size, card, unsat, cert, lower, _⟩ := primeSquare hp large
  have hard (d) (le : 2*d+2 < p) : ¬Refutes Φ d := by
    rintro ⟨r,w,h⟩
    exact lower d le ⟨r,w,embed h⟩
  exact ⟨V, inst, Φ, size, card, unsat, cert, hard _ (by omega), hard, one_round cert⟩

end Span

end PlatosKey
