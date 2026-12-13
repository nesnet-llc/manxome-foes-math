module

public import PlatosKey.Certificate
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

namespace PlatosKey
open Finset

/-! # A converse via the second base-p digit

Expand an integer coefficient into labelled copies. Choosing p copies
extracts the second digit by Lucas's theorem. This may use many terms.
-/
open scoped Classical
namespace Upper

variable {V : Type} {p : ℕ} [Fact p.Prime]

theorem digit (n : ℕ) (h : (n : ZMod (p^2)) = (p : ZMod (p^2))) :
    (n.choose p : ZMod p) = 1 := by
  have prime : p.Prime := Fact.out
  have hp := prime.pos
  have hm := (ZMod.natCast_eq_natCast_iff' n p (p^2)).mp h
  have ht : p < p^2 := by
    rw [pow_two]
    simpa using Nat.mul_lt_mul_of_pos_left prime.one_lt hp
  rw [Nat.mod_eq_of_lt ht, pow_two] at hm
  have hdiv : (n / p : ℕ) % p = 1 := by
    rw [← Nat.mod_mul_right_div_self, hm, Nat.div_self hp]
  have eq := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := p)
  rw [Nat.mod_self, Nat.div_self hp, Nat.choose_zero_right, Nat.choose_one_right, one_mul] at eq
  rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt prime.one_lt]
  exact (show n.choose p % p = (n / p) % p from eq).trans hdiv

abbrev Copy (V : Type) := Σ _c : Clause V, ℕ

noncomputable def copies (Φ : Finset (Clause V)) (wt : Clause V → ZMod (p^2)) :
    Finset (Copy V) := Φ.sigma (fun c => range (wt c).val)

noncomputable def fired (T : Finset (Copy V)) (w : Word V) :=
  T.filter (fun i => i.fst.fails w)

theorem count (Φ : Finset (Clause V)) (wt : Clause V → ZMod (p^2)) (w : Word V) :
    ((fired (copies Φ wt) w).card : ZMod (p^2)) =
      ∑ c ∈ Φ, wt c * failVal (ZMod (p^2)) c w := by
  unfold fired copies
  rw [filter_sigma, card_sigma, Nat.cast_sum]
  apply sum_congr rfl
  intro c _
  by_cases h : c.fails w <;> simp [h, failVal]

noncomputable def term (p : ℕ) (s : Finset (Copy V)) (w : Word V) : ZMod p :=
  if ∀ i ∈ s, i.fst.fails w then 1 else 0

theorem choose_identity (T : Finset (Copy V)) (w : Word V) :
    (∑ s ∈ T.powersetCard p, term p s w) = ((fired T w).card.choose p : ZMod p) := by
  have filt : ((T.powersetCard p).filter (fun s => ∀ i ∈ s, i.fst.fails w)) =
      (fired T w).powersetCard p := by
    ext s
    simp only [mem_filter, mem_powersetCard, fired, subset_iff]
    constructor
    · rintro ⟨⟨sub, hc⟩, h⟩
      exact ⟨fun i hi => ⟨sub hi, h i hi⟩, hc⟩
    · rintro ⟨sub, hc⟩
      exact ⟨⟨fun _ hi => (sub hi).1, hc⟩, fun _ hi => (sub hi).2⟩
  unfold term
  rw [← sum_filter, filt, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]

end Upper

end PlatosKey
