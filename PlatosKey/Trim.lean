module

public import PlatosKey.Certificate

@[expose] public section

namespace PlatosKey
open Finset

/-! # Removing the unused wire names

Coefficients of clauses that coalesce under restriction add. The bound
on the number of variables is on the entire final type, including padding.
-/
open scoped Classical
noncomputable section
variable {I J R V : Type} [Fintype I] [Fintype J] [CommRing R]

def active (Φ : Finset (Clause V)) := Φ.biUnion Clause.vars

theorem active_bound (Φ : Finset (Clause V)) : (active Φ).card ≤ Φ.card * 3 := by
  unfold active
  apply card_biUnion_le.trans
  simp [Clause.three]

variable {Φ : Finset (Clause V)}

theorem inside (c : Φ) : c.val.vars ⊆ active Φ :=
  fun _ h => mem_biUnion.mpr ⟨c.val, c.property, h⟩

def onSupport (c : Φ) : Clause (active Φ) where
  vars := univ.filter (fun v => v.val ∈ c.val.vars)
  three := by
    rw [← c.val.three]
    apply card_bij (fun v _ => v.val)
    · exact fun _ h => (mem_filter.mp h).2
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun b hb => ⟨⟨b,inside c hb⟩, mem_filter.mpr ⟨mem_univ _,hb⟩, rfl⟩
  pattern v := c.val.pattern v.val

def trim (Φ : Finset (Clause V)) : Finset (Clause (active Φ)) :=
  univ.image onSupport

theorem trim_bound (Φ : Finset (Clause V)) : (trim Φ).card ≤ Φ.card := by
  unfold trim
  exact card_image_le.trans (by simp)

theorem trim_fails (c : Φ) (w : Word V) :
    (onSupport c).fails (fun v => w v.val) ↔ c.val.fails w := by
  constructor
  · intro h v hv
    exact h ⟨v, inside c hv⟩ (mem_filter.mpr ⟨mem_univ _, hv⟩)
  · intro h v hv
    exact h v.val (mem_filter.mp hv).2

theorem trim_weighted {b : R} (h : Weighted Φ (fun _ => b)) :
    Weighted (trim Φ) (fun _ => b) := by
  obtain ⟨wt, h⟩ := h
  refine ⟨fun u => ∑ c : Φ, if onSupport c = u then wt c.val else 0, fun w => ?_⟩
  let x : Word V := fun v => if h : v ∈ active Φ then w ⟨v,h⟩ else false
  have hw : (fun v : active Φ => x v.val) = w := by ext v; simp [x, v.property]
  have hv (c : Φ) : failVal R (onSupport c) w = failVal R c.val x := by
    have e := trim_fails c x
    rw [hw] at e
    simp [failVal, e]
  simp only [sum_mul, ite_mul, zero_mul]
  have eq : (∑ c ∈ Φ, wt c * failVal R c x) = b := h x
  rw [sum_comm, ← eq]
  conv_rhs => rw [← sum_attach]
  change (∑ y : Φ, ∑ z ∈ trim Φ, if onSupport y = z then wt y.val * failVal R z w else 0) =
    ∑ y : Φ, wt y.val * failVal R y.val x
  apply sum_congr rfl
  intro c _
  rw [sum_ite_eq, ite_eq_left (show onSupport c ∈ trim Φ from mem_image_of_mem _ (mem_univ c)), hv]

theorem trim_encoding (E : Encoding I J R V Φ) :
    Nonempty (Encoding I J R (active Φ) (trim Φ)) := by
  refine ⟨⟨fun v => E.owner v.val, fun x v => E.decode x v.val, ?_, ?_⟩⟩
  · exact fun s x y h v hv => E.reads s x y h v.val hv
  · intro c hc
    obtain ⟨u, _, rfl⟩ := mem_image.mp hc
    obtain ⟨a, ha⟩ := E.legal u.val u.property
    exact ⟨a, fun x hx h => ha x hx ((trim_fails u _).mp h)⟩
end

end PlatosKey
