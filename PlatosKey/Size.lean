module

public import PlatosKey.Separation

@[expose] public section

namespace PlatosKey

open Finset
open scoped Classical

/-! # A lower bound expressed in the final Boolean instance size

Full support is complete by truth-table expansion. This forces the number of
variables in the hard family to grow and lets us eliminate p from the bound.
-/

namespace Span

/-- One direct deduction at full support works for every finite unsatisfiable
formula. The sum here has one term per word. -/
theorem exhaustive {V : Type} [Fintype V] {Φ : Finset (Clause V)}
    (h : ¬Satisfiable Φ) : Refutes Φ (Fintype.card V) := by
  let e := (Fintype.equivFin (Word V)).symm
  let f := fun i (w : Word V) => if w = e i then (1 : ZMod 2) else 0
  have all (w) : ∑ i, f i w = 1 := by
    simp [f, ← e.symm_apply_eq]
  refine ⟨1, fun _ => false, Or.inr ⟨by simp, ZMod 2, inferInstance, _, f, ?_,
    fun x y _ => (all x).trans (all y).symm, fun hz => one_ne_zero ((all _).symm.trans hz)⟩⟩
  intro i
  have bad : ∃ c ∈ Φ, c.fails (e i) := by
    by_contra! good
    exact h ⟨e i, good⟩
  obtain ⟨c, hc, fail⟩ := bad
  let t := univ \ c.vars
  have size : c.vars.card + t.card ≤ Fintype.card V := by
    rw [show t = univ \ c.vars from rfl, card_sdiff_of_subset (subset_univ _), card_univ]
    have := card_le_univ c.vars
    omega
  refine ⟨_, _, t, e i, 1, size, Or.inl ⟨c, hc, rfl, rfl⟩, ?_⟩
  funext w
  have iff : (Agree id c.vars w c.pattern ∧ Agree id t w (e i)) ↔ w = e i := by
    constructor
    · rintro ⟨a,b⟩
      funext v
      by_cases hv : v ∈ c.vars
      · exact (a v hv).trans (fail v hv).symm
      · exact b v (mem_sdiff.mpr ⟨mem_univ _, hv⟩)
    · rintro rfl
      exact ⟨fail, fun _ _ => rfl⟩
  simp only [f, productTerm, iff]

end Span

/-- Explicit arithmetic used to replace the family parameter by input size. -/
theorem ceiling {p : ℕ} (hp : 5 ≤ p) : 4 * clauseBound p ≤ 2880 * p^2 * digits p := by
  let k := digits p
  have hk : 1 ≤ k := by unfold k digits; omega
  have hn : p-1+p ≤ 2*p := by omega
  have hm : p-1 ≤ p := by omega
  have ha : 17*k + 4 ≤ 21*k := by omega
  have sq : p ≤ p^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left p (show 1 ≤ p by omega)
  have h1 := Nat.mul_le_mul hm
    (Nat.add_le_add (Nat.mul_le_mul hn ha) (le_refl (2*k)))
  have h2 := Nat.mul_le_mul hn
    (Nat.add_le_add (Nat.mul_le_mul hm ha) (le_refl (2*k)))
  unfold clauseBound Compiler.tables
  calc
    _ ≤ 4 * (8 * (p * (2*p * (21*k) + 2*k) + 2*p * (p * (21*k) + 2*k))) := by
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add h1 h2))
    _ = 2688 * p^2 * k + 192 * p * k := by ring
    _ ≤ 2688 * p^2 * k + 192 * p^2 * k :=
      Nat.add_le_add_left (Nat.mul_le_mul_right k (Nat.mul_le_mul_left _ sq)) _
    _ = _ := by unfold k; ring

def inputSize {V : Type} [Fintype V] (Φ : Finset (Clause V)) :=
  Fintype.card V + Φ.card

/-- For any prescribed threshold there is a larger finite instance. Every
semantic refutation on it obeys a bound involving just its width and size. -/
theorem size_lower_bound (threshold : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)),
      threshold < inputSize Φ ∧ ¬Satisfiable Φ ∧
      ∀ d, Refutes Φ d →
        inputSize Φ ≤ 25920 * d^2 * (Nat.log 2 (18 * (inputSize Φ)^2) + 1) := by
  obtain ⟨p, hl, hp⟩ := Nat.exists_infinite_primes (2*threshold+5)
  obtain ⟨V, inst, Φ, size, card, unsat, _, hard, _⟩ := primeSquare hp (by omega)
  let N := inputSize Φ
  have width (d) (r : Refutes Φ d) : p ≤ 2*d + 2 := le_of_not_gt fun e => hard d e r
  obtain ⟨r, w, b⟩ := Span.exhaustive unsat
  have hv := width (Fintype.card V) ⟨r,w,Span.embed b⟩
  have hN : p ≤ 3*N := by unfold N inputSize; omega
  refine ⟨V, inst, Φ, by unfold inputSize; omega, unsat, ?_⟩
  intro d ref
  have hd : p ≤ 3*d := by have := width d ref; omega
  have hk : digits p ≤ Nat.log 2 (18*N^2) + 1 := by
    apply Nat.succ_le_succ
    apply Nat.log_mono_right
    calc
      _ ≤ 2 * (3*N)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN 2)
      _ = _ := by ring
  calc
    inputSize Φ ≤ 4 * clauseBound p := by unfold inputSize; omega
    _ ≤ 2880 * p^2 * digits p := ceiling (by omega)
    _ ≤ 2880 * (3*d)^2 * (Nat.log 2 (18*N^2) + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)) hk
    _ = _ := by unfold N; ring

end PlatosKey
