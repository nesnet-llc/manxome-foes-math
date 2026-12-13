module

public import PlatosKey.Integer.Rows

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # Formal coefficients and equality on the Boolean cube

Evaluation of the multilinear coefficient vector on a table y is its
dot product with y. Boolean monomial tables span all tables over any
commutative ring, including a composite residue ring.
-/

variable {V R : Type} [Fintype V] [CommRing R]

abbrev Weights (V R : Type) := Clause V → Finset V → R

def bounded (Φ : Finset (Clause V)) (d : ℕ) (a : Weights V R) : Prop :=
  ∀ c ∈ Φ, ∀ s : Finset V, d < s.card → a c s = 0

def combine (Φ : Finset (Clause V)) (a : Weights V R) (y : Table V R) : R :=
  ∑ c ∈ Φ, ∑ s : Finset V, a c s * momentRow c s y

def Coeff (Φ : Finset (Clause V)) (d : ℕ) (b : R) : Prop :=
  ∃ a, bounded Φ d a ∧ ∀ y, combine Φ a y = b * y ∅

def Span (Φ : Finset (Clause V)) (d : ℕ) (f : Word V → R) : Prop :=
  ∃ a, bounded Φ d a ∧ ∀ w, combine Φ a (mon R w) = f w

/-- Nonzero constants, including nonunits, and unrestricted choices of modulus. -/
def Refutation (Φ : Finset (Clause V)) (d : ℕ) : Prop :=
  ∃ q : ℕ, 2 ≤ q ∧ ∃ b : ZMod q, b ≠ 0 ∧ Coeff Φ d b

variable {Φ : Finset (Clause V)} {d : ℕ} {b : R}

theorem combine_word (a : Weights V R) (w : Word V) :
    combine Φ a (mon R w) =
    ∑ c ∈ Φ, ∑ s : Finset V, a c s * (mon R w s * failVal R c w) := by
  simp only [combine, row_word]

def unit (s t : Finset V) : R := if t = s then 1 else 0

lemma unit_sum (s : Finset V) :
    (fun t => ∑ u ∈ s.powerset, unit u t) = mon R (fun v => decide (v ∈ s)) := by
  funext t
  simp [unit, mon, mem_powerset, subset_iff]

/-- Boolean evaluation detects every coefficient. This argument uses
only the triangular incidence matrix of subsets, with diagonal one. -/
lemma extend (a : Weights V R) (u : Finset V) (r : R)
    (h : ∀ w, combine Φ a (mon R w) = b + r * mon R w u) :
    ∀ y, combine Φ a y = b * y ∅ + r * y u := by
  let g := fun y : Table V R => combine Φ a y - (b * y ∅ + r * y u)
  have sums {ι : Type} (s : Finset ι) (z : ι → Table V R) :
      g (fun t => ∑ i ∈ s, z i t) = ∑ i ∈ s, g (z i) := by
    simp only [g, combine, row_sum, mul_sum, sum_sub_distrib, sum_add_distrib]
    congr 1
    rw [sum_comm (s := s)]
    exact sum_congr rfl (fun _ _ => sum_comm)
  have scale (k : R) (y : Table V R) :
      g (fun t => k * y t) = k * g y := by
    have hs (c : Clause V) (s) :
        momentRow c s (fun t => k * y t) = k * momentRow c s y := by
      simp only [momentRow, mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    simp only [g, combine, hs, mul_sub, mul_sum]
    congr 1
    · apply sum_congr rfl
      intro c _
      exact sum_congr rfl (fun _ _ => by ring)
    · ring
  have delta (s : Finset V) : g (unit s) = 0 := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      have z : ∑ u ∈ s.powerset, g (unit u) = 0 := by
        rw [← sums, unit_sum]
        simp only [g, h, mon_empty, mul_one, sub_self]
      rw [sum_eq_single_of_mem s (mem_powerset.mpr (Subset.refl s))
        (fun t ht hne => ih t (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp ht,hne⟩))] at z
      exact z
  intro y
  have e : (fun t => ∑ s : Finset V, y s * unit s t) = y := by
    funext t
    simp [unit]
  have z := sums (univ : Finset (Finset V)) (fun s t => y s * unit s t)
  rw [e] at z
  exact sub_eq_zero.mp (z.trans (sum_eq_zero (fun i _ => by rw [scale, delta, mul_zero])))

theorem coeff_iff : Coeff Φ d b ↔ Span Φ d (fun _ => b) := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,ha,fun w => by rw [h, mon_empty, mul_one]⟩
  · rintro ⟨a,ha,h⟩
    refine ⟨a,ha,?_⟩
    have he := extend (Φ := Φ) (b := b) a ∅ 0 (by simpa using h)
    simpa using he

theorem Point.vanish {y : Table V ℤ} (hy : Point Φ d y) (a : Weights V R)
    (ha : bounded Φ d a) : combine Φ a (fun s => (y s : R)) = 0 := by
  apply sum_eq_zero
  intro c hc
  apply sum_eq_zero
  intro s _
  rcases le_or_gt s.card d with hs|hs
  · rw [row_cast, hy.2 c hc s hs, Int.cast_zero, mul_zero]
  · rw [ha c hc s hs, zero_mul]

/-- One integral solution excludes all nonzero constants over every
commutative ring, by transport along the unique map out of ℤ. -/
theorem Point.zero {y : Table V ℤ} (hy : Point Φ d y) (h : Coeff Φ d b) : b = 0 := by
  obtain ⟨a,ha,eq⟩ := h
  have z := eq (fun s => (y s : R))
  rw [hy.1, Int.cast_one, mul_one, hy.vanish a ha] at z
  exact z.symm

theorem Point.blocks {y : Table V ℤ} (hy : Point Φ d y) : ¬Refutation Φ d := by
  rintro ⟨_,_,_,nz,h⟩
  exact nz (hy.zero h)

theorem sound (h : Refutation Φ d) : ¬Satisfiable Φ := by
  intro sat
  obtain ⟨_,p⟩ := model_point sat d
  exact p.blocks h

end
end PlatosKey.Integer
