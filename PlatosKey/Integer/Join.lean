module

public import PlatosKey.Integer.Gate
public import PlatosKey.Integer.Counts

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # One Boolean selector, two valid local encodings -/

variable {X Y I J R : Type} [Fintype I] [Fintype J] [CommRing R]
  {Φ : Finset (Clause X)} {Ψ : Finset (Clause Y)}

abbrev Pair (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) := Option (Side Φ ⊕ Side Ψ)

def left (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) : Port Φ (Pair Φ Ψ) where
  sel := none
  place := ⟨fun v => some (.inl v), fun _ _ h => Sum.inl.inj (Option.some.inj h)⟩
  sep _ := by simp

def right (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) : Port Ψ (Pair Φ Ψ) where
  sel := none
  place := ⟨fun v => some (.inr v), fun _ _ h => Sum.inr.inj (Option.some.inj h)⟩
  sep _ := by simp

def join (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) : Finset (Clause (Pair Φ Ψ)) :=
  (left Φ Ψ).guarded false ∪ (right Φ Ψ).guarded true

theorem join_unsat (h : ¬Satisfiable Φ) (k : ¬Satisfiable Ψ) : ¬Satisfiable (join Φ Ψ) := by
  rintro ⟨w,hw⟩
  cases he : w none with
  | false => exact h ((left Φ Ψ).recover false w he (fun _ hc => hw _ (mem_union_left _ hc)))
  | true => exact k ((right Φ Ψ).recover true w he (fun _ hc => hw _ (mem_union_right _ hc)))

theorem join_bound (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) :
    (join Φ Ψ).card ≤ 2 * Φ.card + 2 * Ψ.card :=
  (card_union_le _ _).trans (Nat.add_le_add (Port.size _ _) (Port.size _ _))

theorem pair_card [Fintype X] [Fintype Y] (Φ : Finset (Clause X)) (Ψ : Finset (Clause Y)) :
    Fintype.card (Pair Φ Ψ) = Fintype.card X + Φ.card + (Fintype.card Y + Ψ.card) + 1 := by
  simp [Pair, Side, Fintype.card_option]

def original (Φ : Finset (Clause X)) : Side Φ → X
  | .inl x => x
  | .inr c => pick c.val

lemma live_reads (E : Encoding I J R X Φ) (s : Stars I J) (x y : Grid I J R) (h : Seen s x y)
    (v : Side Φ) (hv : E.owner (original Φ v) ∈ s) :
    live Φ (E.decode x) v = live Φ (E.decode y) v := by
  have e := E.reads s x y h (original Φ v) hv
  cases v <;> simp only [live, original] at * <;> simp [e]

lemma on_legal {V : Type} (P : Port Φ V) (b : Bool) (E : Encoding I J R X Φ)
    (D : Grid I J R → Word V) (val : ∀ g i, D g (P.place i) = live Φ (E.decode g) i)
    (e : Clause V) (he : e ∈ P.guarded b) :
    ∃ a, ∀ g, Good {a} g → ¬e.fails (D g) := by
  obtain ⟨c,hc,safe⟩ := P.on_clause b e he
  obtain ⟨a,ha⟩ := E.legal c hc
  exact ⟨a, fun g hg => safe _ _ (val g) (ha _ hg)⟩

variable [Nonempty I]

def first (Ψ : Finset (Clause Y)) (E : Encoding I J R X Φ) :
    Encoding I J R (Pair Φ Ψ) (join Φ Ψ) where
  owner
    | some (.inl v) => E.owner (original Φ v)
    | _ => .inl (Classical.arbitrary I)
  decode g
    | some (.inl v) => live Φ (E.decode g) v
    | _ => false
  reads := by
    rintro s x y h (_|v) hv
    · rfl
    cases v with
    | inl v => exact live_reads E _ _ _ h v hv
    | inr => rfl
  legal := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact on_legal (left Φ Ψ) false E _ (fun _ _ => rfl) e he
    · exact ⟨.inl (Classical.arbitrary I), fun _ _ =>
        (right Φ Ψ).off true _ (by change false ≠ true; decide) (fun _ => rfl) e he⟩

def second (Φ : Finset (Clause X)) (E : Encoding I J R Y Ψ) :
    Encoding I J R (Pair Φ Ψ) (join Φ Ψ) where
  owner
    | some (.inr v) => E.owner (original Ψ v)
    | _ => .inl (Classical.arbitrary I)
  decode g
    | none => true
    | some (.inr v) => live Ψ (E.decode g) v
    | some (.inl _) => false
  reads := by
    rintro s x y h (_|v) hv
    · rfl
    cases v with
    | inl => rfl
    | inr v => exact live_reads E _ _ _ h v hv
  legal := by
    intro e he
    rcases mem_union.mp he with he|he
    · exact ⟨.inl (Classical.arbitrary I), fun _ _ =>
        (left Φ Ψ).off false _ (by change true ≠ false; decide) (fun _ => rfl) e he⟩
    · exact on_legal (right Φ Ψ) true E _ (fun _ _ => rfl) e he

end
end PlatosKey.Integer
