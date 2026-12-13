module

public import PlatosKey.Certificate

@[expose] public section

namespace PlatosKey
open Finset

/-! # A compositional compiler for binary addition

Wires are named by their Boolean functions of a single view. Their values
on an arbitrary Boolean assignment are independent inputs. Only a correctly
decoded view must respect the intended functions. All algebraic identities
below hold on *every* assignment. -/

variable {V R A X : Type} [CommRing R] {ok : A → Word V → Prop}

structure Panel (ok : A → Word V → Prop) (X : Type) where
  name : A
  size : ∃ u : Finset V, 3 ≤ u.card
  wire : (X → Bool) → V
  valid : X → Prop
  sound : ∀ w, ok name w → ∃ x, valid x ∧ ∀ f, w (wire f) = f x

namespace Panel

variable (P : Panel ok X)

def bit (R : Type) [CommRing R] (f : X → Bool) (w : Word V) : R :=
  ((w (P.wire f)).toNat : R)

def lo (f : X → ℕ) (x : X) : Bool := decide (f x % 2 = 1)
def hi (f : X → ℕ) (x : X) := f x / 2

theorem lo_val (f : X → ℕ) (x : X) : (lo f x).toNat = f x % 2 := by
  unfold lo
  by_cases h : f x % 2 = 1 <;> simp [h]
  omega

def num (R : Type) [CommRing R] : ℕ → (X → ℕ) → Word V → R
  | 0, _, _ => 0
  | k+1, f, w => P.bit R (lo f) w + 2 * num R k (hi f) w

theorem single (f : X → Bool) (v : R) (h : ∀ x, P.valid x → ((f x).toNat : R) = v) :
    Cost ok 1 (fun w => P.bit R f w - v) := by
  apply Cost.triple P.size P.name (P.wire f) (P.wire f) (P.wire f)
  · intro w y e _ _
    simp only [bit, e]
  · intro w hw
    obtain ⟨x, hx, he⟩ := P.sound w hw
    simp [bit, he, h x hx]

theorem scaleBit (f g : X → Bool) (v : R)
    (h : ∀ x, P.valid x → (f x).toNat = v * ((g x).toNat : R)) :
    Cost ok 1 (fun w => P.bit R f w - v * P.bit R g w) := by
  apply Cost.triple P.size P.name (P.wire f) (P.wire g) (P.wire g)
  · intro w y e e' _
    simp only [bit, e, e']
  · intro w hw
    obtain ⟨x, hx, he⟩ := P.sound w hw
    simp [bit, he, h x hx]

theorem splitBit (R : Type) [CommRing R] (f g t : X → Bool)
    (h : ∀ x, P.valid x → (f x).toNat + (g x).toNat = (t x).toNat) :
    Cost ok 1 (fun w => P.bit R f w + P.bit R g w - P.bit R t w) := by
  apply Cost.triple P.size P.name (P.wire f) (P.wire g) (P.wire t)
  · intro w y e e' e''
    simp only [bit, e, e', e'']
  · intro w hw
    obtain ⟨x, hx, he⟩ := P.sound w hw
    simp only [bit, he, ← Nat.cast_add, h x hx, sub_self]

def both (a b : X → Bool) := fun x => a x && b x
def apart (a b : X → Bool) := fun x => xor (a x) (b x)
def onlyL (a b : X → Bool) := fun x => a x && !b x

theorem halfAdder (R : Type) [CommRing R] (a b : X → Bool) :
    Cost ok 3 (fun w => P.bit R a w + P.bit R b w -
      P.bit R (apart a b) w - 2 * P.bit R (both a b) w) := by
  have one := P.splitBit R (onlyL a b) (both a b) a
    (by intro x _; simp only [onlyL, both]; cases a x <;> cases b x <;> decide)
  have two := P.splitBit R (onlyL b a) (both a b) b
    (by intro x _; simp only [onlyL, both]; cases a x <;> cases b x <;> decide)
  have three := P.splitBit R (onlyL a b) (onlyL b a) (apart a b)
    (by intro x _; simp only [onlyL, apart]; cases a x <;> cases b x <;> decide)
  exact (three.sub (one.add two)).eq (by intro w; ring)

def carry (a b c : X → Bool) :=
  fun x => both a b x || both (apart a b) c x

theorem fullAdder (R : Type) [CommRing R] (a b c : X → Bool) :
    Cost ok 7 (fun w => P.bit R a w + P.bit R b w + P.bit R c w -
      P.bit R (apart (apart a b) c) w - 2 * P.bit R (carry a b c) w) := by
  have h := P.splitBit R (both a b) (both (apart a b) c) (carry a b c)
    (by intro x _; simp only [carry, both, apart]; cases a x <;> cases b x <;> cases c x <;> decide)
  exact (((P.halfAdder R a b).add (P.halfAdder R (apart a b) c)).add (h.mul 2)).eq
    (by intro w; ring)

lemma digitIdentity (a b c : X → Bool) (x : X) :
    (a x).toNat + (b x).toNat + (c x).toNat =
    (apart (apart a b) c x).toNat + 2 * (carry a b c x).toNat := by
  simp only [apart, carry, both]
  cases a x <;> cases b x <;> cases c x <;> decide

theorem ripple (R : Type) [CommRing R] (k : ℕ) (f g t : X → ℕ) (c : X → Bool)
    (spec : ∀ x, P.valid x → f x + g x + (c x).toNat = t x)
    (fits : ∀ x, P.valid x → t x < 2^k) :
    Cost ok (8*k+1) (fun w => P.num R k f w + P.num R k g w + P.bit R c w - P.num R k t w) := by
  induction k generalizing f g t c with
  | zero =>
    have h := P.single c (0 : R) (by
      intro x hx
      have := spec x hx
      have ht := fits x hx
      rw [pow_zero] at ht
      rw [show (c x).toNat = 0 by omega, Nat.cast_zero])
    simpa [num] using h
  | succ k ih =>
    let a := lo f
    let b := lo g
    let z := apart (apart a b) c
    let d := carry a b c
    have digits (x) (hx : P.valid x) :
        z x = lo t x ∧ hi f x + hi g x + (d x).toNat = hi t x := by
      have h : (a x).toNat + (b x).toNat + (c x).toNat =
          (z x).toNat + 2 * (d x).toNat := digitIdentity a b c x
      rw [show (a x).toNat = _ from lo_val f x, show (b x).toNat = _ from lo_val g x] at h
      have := spec x hx
      unfold hi
      have h' := lo_val t x
      have hbit : (z x).toNat ≤ 1 := by cases z x <;> decide
      have inj : ∀ a b : Bool, a.toNat = b.toNat → a = b := by decide
      exact ⟨inj _ _ (by omega), by omega⟩
    have hiCost := ih (hi f) (hi g) (hi t) d (fun x hx => (digits x hx).2)
      (by intro x hx; have h := fits x hx; rw [pow_succ] at h; unfold hi; omega)
    have hz := P.scaleBit z (lo t) (1:R) (by intro x hx; rw [(digits x hx).1, one_mul])
    rw [show 8*(k+1)+1 = 7+1+(8*k+1) by omega]
    apply (((P.fullAdder R a b c).add hz).add (hiCost.mul 2)).eq
    intro w
    simp only [num, a, b, d, z]
    ring

end Panel

end PlatosKey
