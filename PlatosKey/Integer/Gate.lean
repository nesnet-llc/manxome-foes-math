module

public import PlatosKey.Integer.Identities

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # From a guarded ternary clause to two strict ternary clauses

For one distinguished literal, let h record that it is false on the
active side. On the inactive side h is always false. The gate forbids
the combination active, distinguished literal false, h false. The body
clause forbids h true together with falsity of the remaining literals.
-/

abbrev Side {X : Type} (Φ : Finset (Clause X)) := X ⊕ Φ

structure Port {X : Type} (Φ : Finset (Clause X)) (V : Type) where
  sel : V
  place : Side Φ ↪ V
  sep : ∀ i, place i ≠ sel

variable {X V : Type} {Φ : Finset (Clause X)}

def pick (c : Clause X) : X := (card_pos.mp (show 0 < c.vars.card by rw [c.three]; decide)).choose

lemma picked (c : Clause X) : pick c ∈ c.vars := Classical.choose_spec _

def live (Φ : Finset (Clause X)) (w : Word X) : Word (Side Φ)
  | .inl v => w v
  | .inr c => decide (w (pick c.val) = c.val.pattern (pick c.val))

namespace Port

variable (P : Port Φ V)

def raw : X ↪ V := ⟨fun x => P.place (.inl x), fun _ _ h => Sum.inl.inj (P.place.injective h)⟩
def aux (c : Φ) := P.place (.inr c)
def key (c : Φ) := P.raw (pick c.val)

lemma disjoint (x : X) (c : Φ) : P.raw x ≠ P.aux c := by
  intro e
  have h : (Sum.inl x : Side Φ) = Sum.inr c := P.place.injective e
  contradiction

def gate (b : Bool) (c : Φ) : Clause V where
  vars := {P.sel, P.key c, P.aux c}
  three := by
    have h : P.key c ≠ P.aux c := P.disjoint _ _
    have h1 : P.sel ≠ P.key c := (P.sep _).symm
    have h2 : P.sel ≠ P.aux c := (P.sep _).symm
    simp [h,h1,h2]
  pattern v := if v = P.sel then b else
    if v = P.key c then c.val.pattern (pick c.val) else false

def tail (c : Φ) := (c.val.vars.erase (pick c.val)).map P.raw

lemma tail_card (c : Φ) : (P.tail c).card = 2 := by
  rw [tail, card_map, card_erase_of_mem (picked _), c.val.three]

lemma outside (c : Φ) : P.aux c ∉ P.tail c := by
  intro h
  obtain ⟨v,_,e⟩ := mem_map.mp h
  exact P.disjoint v c e

def paint (c : Φ) (v : V) : Bool :=
  decide (∃ i, P.raw i = v ∧ c.val.pattern i = true)

lemma paint_on (c : Φ) (i : X) : P.paint c (P.raw i) = c.val.pattern i := by
  simp [paint, P.raw.injective.eq_iff]

def body (c : Φ) : Clause V where
  vars := insert (P.aux c) (P.tail c)
  three := by rw [card_insert_of_notMem (P.outside c), P.tail_card]
  pattern v := if v = P.aux c then true else P.paint c v

def bad (c : Φ) (w : Word V) := w (P.key c) = c.val.pattern (pick c.val)

lemma gate_iff (b : Bool) (c : Φ) (w : Word V) :
    (P.gate b c).fails w ↔ w P.sel = b ∧ P.bad c w ∧ w (P.aux c) = false := by
  have h : P.aux c ≠ P.key c := (P.disjoint _ _).symm
  have h1 : P.key c ≠ P.sel := P.sep _
  have h2 : P.aux c ≠ P.sel := P.sep _
  simp [Clause.fails, Agree, gate, h, h1, h2, bad]

lemma body_iff (c : Φ) (w : Word V) :
    (P.body c).fails w ↔ w (P.aux c) = true ∧ Agree id (P.tail c) w (P.paint c) := by
  have ne (i) (hi : i ∈ P.tail c) : i ≠ P.aux c := by
    rintro rfl
    exact P.outside c hi
  constructor
  · intro h
    refine ⟨by simpa [body] using h (P.aux c) (mem_insert_self _ _), ?_⟩
    intro i hi
    simpa [body, ne i hi] using h i (mem_insert_of_mem hi)
  · rintro ⟨h,hh⟩ i hi
    rcases mem_insert.mp hi with rfl|hi
    · simpa [body] using h
    · simpa [body, ne i hi] using hh i hi

lemma split_iff (c : Φ) (w : Word V) :
    c.val.fails (w ∘ P.raw) ↔ P.bad c w ∧ Agree id (P.tail c) w (P.paint c) := by
  constructor
  · intro h
    refine ⟨h _ (picked c.val), ?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
    rw [P.paint_on]
    exact h j (mem_erase.mp hj).2
  · rintro ⟨h,hh⟩ i hi
    by_cases e : i = pick c.val
    · subst i
      exact h
    · exact (hh (P.raw i) (mem_map.mpr ⟨i,mem_erase.mpr ⟨e,hi⟩,rfl⟩)).trans (P.paint_on c i)

def guarded (b : Bool) : Finset (Clause V) :=
  univ.image (P.gate b) ∪ univ.image P.body

lemma size (b : Bool) : (P.guarded b).card ≤ 2 * Φ.card :=
  (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans
    (by simp [two_mul]))

lemma recover (b : Bool) (w : Word V) (act : w P.sel = b)
    (sat : ∀ e ∈ P.guarded b, ¬e.fails w) : Satisfiable Φ := by
  refine ⟨w ∘ P.raw, ?_⟩
  intro x hx fail
  let c : Φ := ⟨x,hx⟩
  obtain ⟨bad,tail⟩ := (P.split_iff c w).mp fail
  cases e : w (P.aux c) with
  | false =>
    exact sat _ (mem_union_left _ (mem_image_of_mem (P.gate b) (mem_univ c)))
      ((P.gate_iff _ _ _).mpr ⟨act,bad,e⟩)
  | true =>
    exact sat _ (mem_union_right _ (mem_image_of_mem P.body (mem_univ c)))
      ((P.body_iff _ _).mpr ⟨e,tail⟩)

lemma off (b : Bool) (w : Word V) (sel : w P.sel ≠ b)
    (h : ∀ i, w (P.place i) = false) : ∀ e ∈ P.guarded b, ¬e.fails w := by
  intro e he
  rcases mem_union.mp he with hg|hb
  · obtain ⟨c,_,rfl⟩ := mem_image.mp hg
    rw [P.gate_iff]
    exact fun f => sel f.1
  · obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    rw [P.body_iff]
    simp [aux,h]

/-- Every new clause is justified by just one old clause when the bit
names carry their intended values. -/
lemma on_clause (b : Bool) (e : Clause V) (he : e ∈ P.guarded b) :
    ∃ c ∈ Φ, ∀ (w : Word V) (u : Word X),
      (∀ i, w (P.place i) = live Φ u i) → ¬c.fails u → ¬e.fails w := by
  rcases mem_union.mp he with hg|hb
  · obtain ⟨c,_,rfl⟩ := mem_image.mp hg
    refine ⟨_, c.property, ?_⟩
    intro w u val _ fail
    obtain ⟨_,bad,h⟩ := (P.gate_iff b c w).mp fail
    have eq : u (pick c.val) = c.val.pattern (pick c.val) :=
      (val (.inl (pick c.val))).symm.trans bad
    simp [aux, val, live, eq] at h
  · obtain ⟨c,_,rfl⟩ := mem_image.mp hb
    refine ⟨_, c.property, ?_⟩
    intro w u val ok fail
    obtain ⟨h,t⟩ := (P.body_iff c w).mp fail
    have eq : u (pick c.val) = c.val.pattern (pick c.val) := by
      simpa [aux, val, live] using h
    have rawval : w ∘ P.raw = u := funext fun i => val (.inl i)
    apply ok
    have hh : P.bad c w := (val (.inl (pick c.val))).trans eq
    exact rawval ▸ ((P.split_iff c w).mpr ⟨hh,t⟩)

end Port
end
end PlatosKey.Integer
