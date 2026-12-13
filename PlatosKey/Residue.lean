module

public import PlatosKey.Binary

@[expose] public section

namespace PlatosKey
open Finset

/-! # Compiling sums modulo M with logarithmically many tables per entry -/

namespace Panel
variable {V R A X : Type} [CommRing R] {ok : A → Word V → Prop}
    (P : Panel ok X)

theorem addNat (R : Type) [CommRing R] (k : ℕ) (f g t : X → ℕ)
    (spec : ∀ x, P.valid x → f x + g x = t x)
    (fits : ∀ x, P.valid x → t x < 2^k) :
    Cost ok (8*k+2) (fun w => P.num R k f w + P.num R k g w - P.num R k t w) := by
  have h := P.ripple R k f g t (fun _ => false) (by simpa using spec) fits
  exact (h.sub (P.single (fun _ => false) (0:R) (by simp))).eq (by intro; ring)

theorem constNat (R : Type) [CommRing R] (k : ℕ) (f : X → ℕ) (v : ℕ)
    (spec : ∀ x, P.valid x → f x = v) (fits : v < 2^k) :
    Cost ok k (fun w => P.num R k f w - (v:R)) := by
  induction k generalizing f v with
  | zero =>
    have hv : v = 0 := by simpa using fits
    simpa [num, hv] using (Cost.zero (R := R) (ok := ok))
  | succ k ih =>
    have low := P.single (lo f) (↑(v%2) : R) (by intro x hx; rw [lo_val, spec x hx])
    have high := ih (hi f) (v/2) (by intro x hx; simp [hi, spec x hx])
      (by rw [pow_succ] at fits; omega)
    have val : (↑(v%2) : R) + 2 * ↑(v/2) = v := by
      simpa using congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div v 2)
    apply ((high.mul 2).add low).eq
    intro w
    simp only [num]
    rw [← val]
    ring

theorem timesBit (R : Type) [CommRing R] (k : ℕ) (f : X → ℕ) (v : ℕ) (b : X → Bool)
    (spec : ∀ x, P.valid x → f x = v * (b x).toNat) (fits : v < 2^k) :
    Cost ok k (fun w => P.num R k f w - (v:R) * P.bit R b w) := by
  induction k generalizing f v with
  | zero =>
    have hv : v = 0 := by simpa using fits
    simpa [num, hv] using (Cost.zero (R := R) (ok := ok))
  | succ k ih =>
    have low := P.scaleBit (lo f) b (↑(v%2) : R) (by
      intro x hx
      rw [lo_val, spec x hx]
      cases b x <;> simp)
    have high := ih (hi f) (v/2) (by
      intro x hx
      rw [hi, spec x hx]
      cases b x <;> simp) (by rw [pow_succ] at fits; omega)
    have val : (↑(v%2) : R) + 2 * ↑(v/2) = v := by
      simpa using congrArg (Nat.cast : ℕ → R) (Nat.mod_add_div v 2)
    apply ((high.mul 2).add low).eq
    intro w
    simp only [num]
    rw [← val]
    ring

variable {M k : ℕ} [NeZero M]

def res (k : ℕ) (f : X → ZMod M) := P.num (ZMod M) k (fun x => (f x).val)

theorem addRes (bound : 2*M ≤ 2^k) (f g : X → ZMod M) :
    Cost ok (17*k+4) (fun w => P.res k f w + P.res k g w - P.res k (f+g) w) := by
  let a := fun x => (f x).val
  let b := fun x => (g x).val
  let c := fun x => (f x + g x).val
  let t := fun x => a x + b x
  let carry := fun x => decide (M ≤ t x)
  let q := fun x => M * (carry x).toNat
  have fits (x) (_ : P.valid x) : t x < 2^k := by
    have hx := (f x).val_lt
    have hy := (g x).val_lt
    unfold t a b
    omega
  have spec (x) (_ : P.valid x) : c x + q x = t x := by
    unfold c q carry t a b
    by_cases h : M ≤ (f x).val + (g x).val
    · simpa [h] using (ZMod.val_add_val_of_le h).symm
    · simp [h, ZMod.val_add_of_lt (Nat.lt_of_not_ge h)]
  have one := P.addNat (ZMod M) k a b t (fun _ _ => rfl) fits
  have two := P.addNat (ZMod M) k c q t spec fits
  have hm := NeZero.pos M
  have three := P.timesBit (ZMod M) k q M carry (fun _ _ => rfl) (by omega)
  rw [show 17*k+4 = 8*k+2+(8*k+2)+k by omega]
  apply ((one.sub two).add three).eq
  intro w
  simp only [res, a, b, c, Pi.add_apply, ZMod.natCast_self]
  ring

/-- The identity holds on every word. The final value is fixed only on
the legal view, and forcing it costs k more tables. -/
theorem sumRes {ι : Type} (bound : 2*M ≤ 2^k) (s : Finset ι) (F : ι → X → ZMod M) :
    Cost ok (s.card * (17*k+4) + k)
      (fun w => (∑ i ∈ s, P.res k (F i) w) - P.res k (∑ i ∈ s, F i) w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz := P.constNat (ZMod M) k (fun _ => (0 : ZMod M).val) 0 (by simp)
      (by have := NeZero.pos M; omega)
    simpa [res] using hz.mul (-1)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, add_mul, one_mul, add_right_comm]
    apply (ih.add (P.addRes bound (F i) (∑ j ∈ s, F j))).eq
    intro w
    simp only [sum_insert hi]
    ring

theorem impose {ι : Type} [Fintype ι] (bound : 2*M ≤ 2^k) (F : ι → X → ZMod M)
    (valid : ∀ x, P.valid x → ∑ i, F i x = 1) :
    Cost ok (Fintype.card ι * (17*k+4) + 2*k)
      (fun w => (∑ i, P.res k (F i) w) - 1) := by
  have h := P.sumRes bound univ F
  have eval (s : Finset ι) (x : X) : (∑ i ∈ s, F i) x = ∑ i ∈ s, F i x := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [sum_insert hi, ih]
  have he := P.constNat (ZMod M) k (fun x => ((∑ i, F i) x).val) (1:ZMod M).val
    (by intro x hx; rw [eval, valid _ hx])
    (by have := (1:ZMod M).val_lt; omega)
  rw [card_univ] at h
  rw [show Fintype.card ι * (17*k+4) + 2*k =
    Fintype.card ι * (17*k+4) + k + k by omega]
  apply (h.add he).eq
  intro w
  simp [res]

end Panel

end PlatosKey
