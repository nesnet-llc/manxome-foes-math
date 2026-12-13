module

public import PlatosKey.Certificate
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

namespace PlatosKey.Integer

open Finset
open scoped Classical
noncomputable section

/-! # The square-free moment system

The multiplier budget d counts variables in the monomial alone, even
when its support overlaps the clause. The remaining three factors
come from one failure pattern.
-/

variable {V R : Type} [CommRing R]

abbrev Table (V R : Type) := Finset V → R

def bit (R : Type) [CommRing R] (b : Bool) : R := if b then 1 else 0

def mon (R : Type) [CommRing R] (w : Word V) : Table V R :=
  fun s => if ∀ v ∈ s, w v = true then 1 else 0

@[simp] lemma mon_empty (w : Word V) : mon R w ∅ = 1 := by simp [mon]

lemma mon_union (w : Word V) (s t : Finset V) :
    mon R w (s ∪ t) = mon R w s * mon R w t := by
  have iff : (∀ v ∈ s ∪ t, w v = true) ↔
      (∀ v ∈ s, w v = true) ∧ (∀ v ∈ t, w v = true) := by
    simp only [mem_union]
    grind
  simp only [mon, iff]
  split_ifs <;> simp_all

lemma mon_prod (w : Word V) (s : Finset V) :
    (∏ i ∈ s, bit R (w i)) = mon R w s := by
  by_cases h : ∀ i ∈ s, w i = true
  · exact (prod_eq_one (fun i hi => by simp [bit, h i hi])).trans (by rw [mon, ite_eq_left h])
  · rw [mon, ite_eq_right h]
    push Not at h
    obtain ⟨i,hi,he⟩ := h
    exact prod_eq_zero hi (by simp [bit, he])

/-- General pattern, with all variables outside s ignored. -/
def pattern (R : Type) [CommRing R] (s : Finset V) (b w : Word V) : R :=
  if Agree id s w b then 1 else 0

def pos (s : Finset V) (b : Word V) := s.filter fun i => b i = true
def neg (s : Finset V) (b : Word V) := s.filter fun i => b i = false

lemma expand (s : Finset V) (b w : Word V) :
    pattern R s b w = ∑ t ∈ (neg s b).powerset,
      (-1:R)^t.card * mon R w (pos s b ∪ t) := by
  have fac : pattern R s b w =
      mon R w (pos s b) * ∏ i ∈ neg s b, (1 - bit R (w i)) := by
    by_cases h : Agree id s w b
    · have hp : ∀ i ∈ pos s b, w i = true := fun i hi =>
        (h i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2
      have hn : ∀ i ∈ neg s b, w i = false := fun i hi =>
        (h i (mem_filter.mp hi).1).trans (mem_filter.mp hi).2
      rw [prod_eq_one (fun i hi => by simp [hn i hi, bit])]
      rw [pattern, ite_eq_left h, mon, ite_eq_left hp, mul_one]
    · rw [pattern, ite_eq_right h]
      unfold Agree at h
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      cases e : b i with
      | true =>
        have no : ¬∀ j ∈ pos s b, w j = true := fun he =>
          ne ((he i (mem_filter.mpr ⟨hi,e⟩)).trans e.symm)
        simp [mon, no]
      | false =>
        have hw : w i = true := by cases a : w i <;> simp_all
        have hn : i ∈ neg s b := mem_filter.mpr ⟨hi,e⟩
        rw [prod_eq_zero hn (by simp [hw, bit]), mul_zero]
  rw [fac, prod_sub, mul_sum]
  exact sum_congr rfl (fun t _ => by rw [prod_const_one, mon_prod, mon_union]; ring)

/-- The exact inclusion-exclusion row obtained from X^s times a failure. -/
def momentRow (c : Clause V) (s : Finset V) (y : Table V R) : R :=
  ∑ t ∈ (neg c.vars c.pattern).powerset,
    (-1:R)^t.card * y (s ∪ (pos c.vars c.pattern ∪ t))

theorem row_word (c : Clause V) (s : Finset V) (w : Word V) :
    momentRow c s (mon R w) = mon R w s * failVal R c w := by
  change _ = _ * pattern R c.vars c.pattern w
  rw [expand, mul_sum]
  exact sum_congr rfl (fun t _ => by rw [mon_union]; ring)

lemma row_sum {ι : Type} (c : Clause V) (s : Finset V) (u : Finset ι)
    (ys : ι → Table V R) :
    momentRow c s (fun a => ∑ i ∈ u, ys i a) = ∑ i ∈ u, momentRow c s (ys i) := by
  simp only [momentRow, mul_sum]
  rw [sum_comm]

lemma row_cast (c : Clause V) (s : Finset V) (y : Table V ℤ) :
    momentRow c s (fun a => (y a : R)) = ((momentRow c s y : ℤ) : R) := by
  simp [momentRow]

def Point (Φ : Finset (Clause V)) (d : ℕ) (y : Table V ℤ) : Prop :=
  y ∅ = 1 ∧ ∀ c ∈ Φ, ∀ s : Finset V, s.card ≤ d → momentRow c s y = 0

theorem model_point {Φ : Finset (Clause V)} (h : Satisfiable Φ) (d : ℕ) :
    ∃ y, Point Φ d y := by
  obtain ⟨w, hw⟩ := h
  exact ⟨mon ℤ w, mon_empty _, fun c hc s _ => by simp [row_word, failVal, hw c hc]⟩

end
end PlatosKey.Integer
