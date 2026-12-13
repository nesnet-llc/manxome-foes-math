module

public import PlatosKey.Unique.Bank
public import PlatosKey.Unique.Code

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A complete table of intermediate results on subsets costs a constant
per bounded-fan-in test. Fix a predecessor for every nonempty subset. -/
variable {P H V X : Type} [Fintype V] [Fintype X] {G : Graph P H}
  {C : Finset (Word P)} {E : Word P → Choice P H → Word V}

theorem gates (big : 3 ≤ Fintype.card V) (wire : X → V) (aux : Finset X → V)
    (ideal : Word V → Finset X → Bool) (base : Bool) (op : Bool → Bool → Bool)
    (nil : ∀ w, ideal w ∅ = base)
    (step : ∀ w s i, i ∈ s → ideal w s = op (w (wire i)) (ideal w (s.erase i)))
    (safe : ∀ z ∈ C, ∀ x s, E z x (aux s) = ideal (E z x) s) :
    Bank G C E (fun w => ∀ s, w (aux s) = ideal w s) (2^Fintype.card X) := by
  have each (s : Finset X) : ∃ p : Word V → Prop, Bank G C E p 1 ∧
      ∀ w, (∀ t ⊂ s, w (aux t) = ideal w t) → (p w ↔ w (aux s) = ideal w s) := by
    rcases s.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · refine ⟨fun w => w (aux ∅) = base,atom big {aux ∅} (by simp) ?_ ?_,?_⟩
      · intro x y h
        exact congrArg (· = base) (h _ (mem_singleton_self _))
      · intro z hz x
        rw [safe z hz,nil]
      · intro w _; rw [nil]
    · let t := s.erase i
      refine ⟨fun w => w (aux s) = op (w (wire i)) (w (aux t)),
        atom big _ (triple (aux s) (wire i) (aux t)) ?_ ?_,?_⟩
      · intro x y h
        dsimp only
        rw [h (aux s) (by simp),h (wire i) (by simp),h (aux t) (by simp)]
      · intro z hz x
        rw [safe z hz,safe z hz,step _ _ _ hi]
      · intro w e
        dsimp only
        rw [e t (erase_ssubset hi),step w _ _ hi]
  choose p cost ok using each
  have b := Bank.all p cost
  have eq : (fun w => ∀ s, p s w) = (fun w => ∀ s, w (aux s) = ideal w s) := by
    funext w
    apply propext
    constructor
    · intro a s
      induction s using Finset.strongInductionOn with
      | _ s ih => exact (ok s w ih).mp (a s)
    · exact fun a s => (ok s w (fun t _ => a t)).mpr (a s)
  rw [eq] at b
  simpa using b

def anyBit (v : X → Bool) (s : Finset X) := decide (∃ i ∈ s, v i = true)
def oddBit (v : X → Bool) (s : Finset X) := unpack (∑ i ∈ s, digit (v i))

theorem any_step (v : X → Bool) (s : Finset X) (i : X) (hi : i ∈ s) :
    anyBit v s = (v i || anyBit v (s.erase i)) := by
  apply Bool.eq_iff_iff.mpr
  simp [anyBit,mem_erase]
  grind

omit [Fintype X] in
theorem odd_step (v : X → Bool) (s : Finset X) (i : X) (hi : i ∈ s) :
    oddBit v s = unpack (digit (v i) + digit (oddBit v (s.erase i))) := by
  unfold oddBit
  rw [digit_unpack,add_sum_erase s (fun j => digit (v j)) hi]

end
end PlatosKey.Unique
