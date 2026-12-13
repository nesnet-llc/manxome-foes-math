module

public import PlatosKey.Integer.Identities

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # Finite spans and high-degree completeness -/

variable {V R : Type} [Fintype V] [CommRing R] {Φ : Finset (Clause V)}
  {d : ℕ} {f g : Word V → R}

theorem Span.add (hf : Span Φ d f) (hg : Span Φ d g) :
    Span Φ d (fun w => f w + g w) := by
  obtain ⟨a,ha,ea⟩ := hf
  obtain ⟨b,hb,eb⟩ := hg
  refine ⟨fun c s => a c s + b c s, fun c hc s hs => by simp only [ha c hc s hs, hb c hc s hs, add_zero],
    fun w => ?_⟩
  dsimp only
  rw [← ea, ← eb]
  simp only [combine, add_mul, sum_add_distrib]

theorem Span.scale (k : R) (hf : Span Φ d f) :
    Span Φ d (fun w => k * f w) := by
  obtain ⟨a,ha,ea⟩ := hf
  refine ⟨fun c s => k * a c s, fun c hc s hs => by simp only [ha c hc s hs, mul_zero], fun w => ?_⟩
  dsimp only
  rw [← ea]
  simp only [combine, mul_sum, mul_assoc]

theorem Span.sum {ι : Type} (t : Finset ι) (F : ι → Word V → R)
    (h : ∀ i ∈ t, Span Φ d (F i)) : Span Φ d (fun w => ∑ i ∈ t, F i w) := by
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ _ _ _ => rfl, by simp [combine]⟩
  | @insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Span.basic {c : Clause V} (hc : c ∈ Φ) {s : Finset V} (hs : s.card ≤ d) :
    Span Φ d (fun w => mon R w s * failVal R c w) := by
  refine ⟨fun e t => if e = c then (if t = s then 1 else 0) else 0, ?_, ?_⟩
  · intro e _ t ht
    have ne : t ≠ s := by rintro rfl; omega
    simp [ne]
  intro w
  rw [combine_word]
  simp [ite_mul, hc]

/-- Expansion of negative multiplier literals never increases their count. -/
theorem Span.literal {c : Clause V} (hc : c ∈ Φ) {s : Finset V} (hs : s.card ≤ d)
    (b : Word V) : Span Φ d (fun w => pattern R s b w * failVal R c w) := by
  have eq : (fun w => pattern R s b w * failVal R c w) =
      (fun w => ∑ t ∈ (neg s b).powerset, (-1 : R)^t.card *
        (mon R w (pos s b ∪ t) * failVal R c w)) := by
    funext w
    rw [expand, sum_mul]
    simp only [mul_assoc]
  rw [eq]
  apply Span.sum _ (fun t w => (-1 : R)^t.card *
        (mon R w (pos s b ∪ t) * failVal R c w))
  intro t ht
  have sub : pos s b ∪ t ⊆ s := union_subset (filter_subset _ _)
    ((mem_powerset.mp ht).trans (filter_subset _ _))
  exact Span.scale _ (Span.basic hc ((card_le_card sub).trans hs))

theorem Span.mono {k : ℕ} (hf : Span Φ d f) (le : d ≤ k) : Span Φ k f := by
  obtain ⟨a,ha,eq⟩ := hf
  exact ⟨a,fun c hc s hs => ha c hc s (lt_of_le_of_lt le hs),eq⟩

theorem Refutation.mono {k : ℕ} (h : Refutation Φ d) (le : d ≤ k) : Refutation Φ k := by
  obtain ⟨q,hq,b,nz,cert⟩ := h
  exact ⟨q,hq,b,nz,coeff_iff.mpr ((coeff_iff.mp cert).mono le)⟩

theorem single_word (h : ¬Satisfiable Φ) (b : Word V) :
    Span Φ (Fintype.card V - 3) (fun w => if w = b then (1 : R) else 0) := by
  have bad : ∃ c ∈ Φ, c.fails b := by
    by_contra! good
    exact h ⟨b,good⟩
  obtain ⟨c,hc,fail⟩ := bad
  let s := univ \ c.vars
  have size : s.card ≤ Fintype.card V - 3 := by
    rw [show s = univ \ c.vars from rfl, card_sdiff_of_subset (subset_univ _), card_univ, c.three]
  have eq : (fun w => if w = b then (1 : R) else 0) =
      (fun w => pattern R s b w * failVal R c w) := by
    funext w
    have iff : (Agree id s w b ∧ c.fails w) ↔ w = b := by
      constructor
      · rintro ⟨a,r⟩
        funext v
        by_cases hv : v ∈ c.vars
        · exact (r v hv).trans (fail v hv).symm
        · exact a v (mem_sdiff.mpr ⟨mem_univ _,hv⟩)
      · rintro rfl
        exact ⟨fun _ _ => rfl, fail⟩
    simp only [← iff]
    unfold pattern failVal
    split_ifs <;> simp_all
  rw [eq]
  exact Span.literal hc size b

/-- Full multiplier support outside one failed clause suffices. -/
theorem exhaustive (h : ¬Satisfiable Φ) : Coeff Φ (Fintype.card V - 3) (1 : R) := by
  apply coeff_iff.mpr
  have hs := Span.sum univ (fun b w : Word V => if w = b then (1 : R) else 0)
    (fun b _ => single_word h b)
  simpa using hs

theorem complete_iff : Refutation Φ (Fintype.card V - 3) ↔ ¬Satisfiable Φ :=
  ⟨sound, fun h => ⟨2,le_rfl,1,one_ne_zero,exhaustive h⟩⟩

end
end PlatosKey.Integer
