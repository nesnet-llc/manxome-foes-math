module

public import PlatosKey.Integer.Join
public import PlatosKey.Compiler
public import PlatosKey.Trim

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical

/-! # Coprime masses create an integer point on an unsatisfiable join -/

variable {V X Y I J : Type} {Φ : Finset (Clause V)} {d B C : ℕ}

theorem bezout {y z : Table V ℤ} (hy : Mass Φ d B y) (hz : Mass Φ d C z)
    (cop : Nat.Coprime B C) : ∃ u, Point Φ d u := by
  let a := Nat.gcdA B C
  let b := Nat.gcdB B C
  refine ⟨fun t => y t * a + z t * b, ?_, ?_⟩
  · dsimp only
    rw [hy.1, hz.1]
    have h := Nat.gcd_eq_gcd_ab B C
    rw [cop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  intro c hc s hs
  have dist :
      momentRow c s (fun t => y t * a + z t * b) =
        momentRow c s y * a + momentRow c s z * b := by
    simp only [momentRow, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  rw [dist, hy.2 c hc s hs, hz.2 c hc s hs, zero_mul, zero_mul, add_zero]

variable [Fintype I] [Fintype J] [Nonempty I]

/-- Any two encodings on these dimensions and coprime alphabets yield
a single integral moment table, before the proof modulus is chosen. -/
theorem join_point {A : Finset (Clause X)} {D : Finset (Clause Y)}
    {p q : ℕ} [NeZero p] [NeZero q] (cop : Nat.Coprime p q)
    (hi : d + 4 < Fintype.card I) (hj : d + 4 < Fintype.card J)
    (E : Encoding I J (ZMod p) X A) (F : Encoding I J (ZMod q) Y D) :
    ∃ u, Point (join A D) d u := by
  classical
  obtain ⟨y,hy⟩ := counts (first D E) hi hj
  obtain ⟨z,hz⟩ := counts (second A F) hi hj
  exact bezout hy hz (Nat.Coprime.of_dvd (mass_dvd I J p) (mass_dvd I J q)
    ((cop.pow _ _).pow _ _))

def limit (d : ℕ) := 8 * Compiler.tables (d+6) (d+5) 3

/-- The earlier strict compiler is applied at fixed digit length three.
A one-row imbalance leaves a constant 1 in the chosen residue ring. -/
theorem side (d p : ℕ) [NeZero p] (fits : 2*p ≤ 2^3) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)),
      Fintype.card V ≤ 3 * limit d ∧ Φ.card ≤ limit d ∧
      Weighted Φ (fun _ => (1 : ZMod p)) ∧
      Nonempty (Encoding (Fin (d+6)) (Fin (d+5)) (ZMod p) V Φ) := by
  classical
  let I := Fin (d+6)
  let J := Fin (d+5)
  obtain ⟨Γ, bound, ok, cert⟩ :=
    Compiler.compile (I := I) (J := J) (M := p) 3 fits
  have size : Γ.card ≤ limit d := by simpa [limit, I, J] using bound
  have eq : (Fintype.card I : ZMod p) - Fintype.card J = 1 := by
    have hi : Fintype.card I = Fintype.card J + 1 := by simp [I,J]
    rw [hi, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  rw [eq] at cert
  obtain ⟨E⟩ := Compiler.encode ok
  refine ⟨active Γ, inferInstance, trim Γ, ?_, (trim_bound Γ).trans size,
    trim_weighted cert, trim_encoding E⟩
  rw [Fintype.card_coe]
  have := active_bound Γ
  omega

def size {V : Type} [Fintype V] (Φ : Finset (Clause V)) :=
  Fintype.card V + Φ.card

lemma bound (d : ℕ) : 12 * limit d + 1 ≤ 10560 * (d + 6)^2 + 1 := by
  unfold limit Compiler.tables
  have e : 10560 * (d + 6)^2 + 1 =
      12 * (8 * ((d+5) * ((d+6)*(17*3+4) + 2*3) +
      (d+6) * ((d+5)*(17*3+4) + 2*3))) + 1 + (9408*d + 57024) := by ring
  rw [e]
  exact Nat.le_add_right _ _

theorem small_join [Fintype X] [Fintype Y] {A : Finset (Clause X)} {D : Finset (Clause Y)}
    (x : Fintype.card X ≤ 3 * limit d) (a : A.card ≤ limit d)
    (y : Fintype.card Y ≤ 3 * limit d) (b : D.card ≤ limit d) :
    size (join A D) ≤ 10560 * (d+6)^2 + 1 := by
  apply le_trans _ (bound d)
  rw [size, pair_card]
  have := join_bound A D
  omega

/-- Keep both component identities and the resulting table exposed to
allow stronger statements about one-bit case analysis. -/
theorem construction (d : ℕ) :
    ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y)
      (A : Finset (Clause X)) (D : Finset (Clause Y)),
      Weighted A (fun _ => (1 : ZMod 2)) ∧ Weighted D (fun _ => (1 : ZMod 3)) ∧
      ¬Satisfiable (join A D) ∧ size (join A D) ≤ 10560 * (d+6)^2 + 1 ∧
      ∃ y, Point (join A D) d y := by
  obtain ⟨X, fx, A, sx, sa, ca, ⟨E⟩⟩ := side d 2 (by decide)
  obtain ⟨Y, fy, D, sy, sb, cb, ⟨F⟩⟩ := side d 3 (by decide)
  exact ⟨X,Y,fx,fy,A,D,ca,cb,
    join_unsat (ca.unsat one_ne_zero) (cb.unsat one_ne_zero), small_join sx sa sy sb,
    join_point (by decide) (by simp) (by simp) E F⟩

/-- No fixed multiplier degree is complete on finite strict 3-CNF. -/
theorem no_fixed_degree (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)),
      ¬Satisfiable Φ ∧ size Φ ≤ 10560 * (d+6)^2 + 1 ∧
      (∃ y, Point Φ d y) ∧ ¬Refutation Φ d := by
  obtain ⟨X,Y,fx,fy,A,D,_,_,h,s,y,hy⟩ := construction d
  exact ⟨_, inferInstance, join A D, h, s, ⟨y,hy⟩, hy.blocks⟩

end PlatosKey.Integer
