module

public import PlatosKey.Matching
public import PlatosKey.Uniform

@[expose] public section

namespace PlatosKey
open Finset

/-! # A proof system allowing repeated field changes

A context is a set of Boolean coordinates. A pattern is specified by a full
word, of which only the restriction to the context matters. The rules are
semantic on the Boolean cube. They allow arbitrary local multipliers. -/
abbrev Word (V : Type) := V → Bool

structure Clause (V : Type) where
  vars : Finset V
  three : vars.card = 3
  pattern : Word V

def Clause.fails {V : Type} (c : Clause V) (x : Word V) : Prop :=
  Agree id c.vars x c.pattern

def Satisfiable {V : Type} (Φ : Finset (Clause V)) : Prop :=
  ∃ x, ∀ c ∈ Φ, ¬c.fails x

variable {V : Type}

/-- A summand has local support and vanishes unless either an original
clause or a previously excluded subpattern is violated. -/
def Allowed (Φ : Finset (Clause V)) (d : ℕ) (prev : Finset V → Word V → Prop)
    {K : Type} [Field K] (f : Word V → K) :=
  ∃ t : Finset V, t.card ≤ d ∧ Reads id t f ∧
    ((∃ c ∈ Φ, ∀ x, f x ≠ 0 → c.fails x) ∨
      (∀ x, f x ≠ 0 → ∃ u ⊆ t, prev u x))

/-- Each finite round can use any field and any finite sum. The sum must
itself be local to the output context, but the terms need not be. -/
def Banned (Φ : Finset (Clause V)) (d : ℕ) : ℕ → Finset V → Word V → Prop
  | 0, _, _ => False
  | r+1, s, x => Banned Φ d r s x ∨
      ∃ (K : Type) (_ : Field K) (n : ℕ) (f : Fin n → Word V → K),
        (∀ i, Allowed Φ d (Banned Φ d r) (f i)) ∧
        Reads id s (fun y => ∑ i, f i y) ∧ (∑ i, f i x) ≠ 0

def Refutes (Φ : Finset (Clause V)) (d : ℕ) :=
  ∃ r x, Banned Φ d r ∅ x

/-- The rule is sound independently of the flow construction. -/
theorem bans_sound {Φ : Finset (Clause V)} {d} (h : Satisfiable Φ) : ¬Refutes Φ d := by
  obtain ⟨y, hy⟩ := h
  have aux (r) : ∀ s x, Agree id s x y → ¬Banned Φ d r s x := by
    induction r with
    | zero => simp [Banned]
    | succ r ih =>
      intro s x e b
      rcases b with old | ⟨K, inst, n, f, hf, loc, ne⟩
      · exact ih s x e old
      apply ne
      rw [show (∑ i, f i x) = ∑ i, f i y from loc x y e]
      apply sum_eq_zero
      intro i _
      obtain ⟨_, _, _, orig|prev⟩ := hf i
      · obtain ⟨c, hc, bad⟩ := orig
        exact of_not_not fun h => hy c hc (bad y h)
      · by_contra hn
        obtain ⟨u, _, hu⟩ := prev y hn
        exact ih u y (fun _ _ => rfl) hu
  rintro ⟨r,x,hb⟩
  exact aux r ∅ x (by simp [Agree]) hb

variable {I J R K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing R]

/-- A compiler only owes locality and satisfaction of individual clauses
whenever their controlling row or column is correct. -/
structure Encoding (I J R V : Type) [Fintype I] [Fintype J] [CommRing R]
    (Φ : Finset (Clause V)) where
  owner : V → I ⊕ J
  decode : Grid I J R → Word V
  reads : ∀ s x y, Seen s x y → Agree owner s (decode x) (decode y)
  legal : ∀ c ∈ Φ, ∃ a, ∀ x, Good {a} x → ¬c.fails (decode x)

omit [DecidableEq I] [DecidableEq J] in
lemma Good.mono {u t : Stars I J} {x : Grid I J R} (h : Good u x) (ht : t ⊆ u) :
    Good t x :=
  ⟨fun i hi => h.1 i (ht hi), fun j hj => h.2 j (ht hj)⟩

variable {Φ : Finset (Clause V)} {d : ℕ}

theorem Encoding.localize (E : Encoding I J R V Φ) [Field K]
    (s : Finset V) (f : Word V → K) (h : Reads id s f) :
    Reads E.owner (s.image E.owner) f :=
  fun x y e => h x y (fun v hv => e v (mem_image_of_mem E.owner hv))

theorem Encoding.lift (E : Encoding I J R V Φ) [Field K] {s : Stars I J} {x : Grid I J R}
    (a : Atlas K d s x) :
    ∃ m : Mean (Word V) K, ∀ t : Stars I J, t.card ≤ d → ∀ f c,
      Reads E.owner t f →
      (∀ y, Seen s y x → Good t y → f (E.decode y) = c) → m.eval f = c := by
  let law (t : Stars I J) := (a.law t).map E.decode
  obtain ⟨m, hm⟩ := glueWidth (o := E.owner) d law (by
    intro u hu t ht f hf
    exact a.marg u hu t ht (f ∘ E.decode) (fun y z e => hf _ _ (E.reads t y z e)))
  refine ⟨m, ?_⟩
  intro t ht f c hf h
  rw [hm _ ht _ hf]
  exact a.support t ht (f ∘ E.decode) c h

/-- The central transfer invariant. A pin of at most d bits cannot be
excluded when it comes from a grid correct on its exposed stars. -/
theorem Encoding.survives (E : Encoding I J R V Φ)
    (laws : ∀ (K : Type) [Field K] (s : Stars I J), s.card ≤ d →
      ∀ x : Grid I J R, Good s x → Nonempty (Atlas K (d+1) s x))
    (r : ℕ) :
    ∀ (s : Finset V), s.card ≤ d → ∀ x, Good (s.image E.owner) x →
      ¬Banned Φ d r s (E.decode x) := by
  induction r with
  | zero => simp [Banned]
  | succ r ih =>
    intro s hs x hx b
    rcases b with old | ⟨K, inst, n, f, hf, loc, ne⟩
    · exact ih s hs x hx old
    have size : (s.image E.owner).card ≤ d := card_image_le.trans hs
    obtain ⟨atlas⟩ := laws K _ size x hx
    obtain ⟨m, hm⟩ := E.lift atlas
    have e := hm _ (Nat.le_succ_of_le size) _ (∑ i, f i (E.decode x))
      (E.localize _ _ loc) (fun y hy _ =>
        E.localize _ _ loc _ _ (E.reads _ _ _ hy))
    apply ne
    rw [← e, m.sum]
    apply sum_eq_zero
    intro i _
    obtain ⟨t, ht, lt, orig|prev⟩ := hf i
    · obtain ⟨c, hc, bad⟩ := orig
      obtain ⟨a, ha⟩ := E.legal c hc
      apply hm (insert a (t.image E.owner))
        ((card_insert_le _ _).trans (Nat.succ_le_succ (card_image_le.trans ht)))
        _ _ ((E.localize _ _ lt).mono (subset_insert _ _))
      intro y _ gy
      exact of_not_not fun h => ha y (gy.mono (singleton_subset_iff.mpr (mem_insert_self _ _)))
        (bad _ h)
    · apply hm _ (Nat.le_succ_of_le (card_image_le.trans ht)) _ _ (E.localize _ _ lt)
      intro y _ gy
      by_contra hn
      obtain ⟨u, hu, h⟩ := prev _ hn
      exact ih u ((card_le_card hu).trans ht) y (gy.mono (image_mono E.owner hu)) h

/-- Both branches work on the very same admissible patterns. -/
theorem field_barrier {p : ℕ} (hp : p.Prime)
    (hi : Fintype.card I = Fintype.card J + p)
    (hj : Fintype.card J + 1 = p) (hd : d + (d+1) < Fintype.card J)
    (E : Encoding I J (ZMod (p^2)) V Φ) : ¬Refutes Φ d := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have laws (K : Type) [Field K] (s : Stars I J) (hs : s.card ≤ d)
      (x : Grid I J (ZMod (p^2))) (hx : Good s x) : Nonempty (Atlas K (d+1) s x) := by
    by_cases h : (p : K) = 0
    · exact Draw.matchingAtlas s x hx hp h hi hj (by omega)
    · exact uniformAtlas s x hx (by omega) (by omega) h
  rintro ⟨r, w, b⟩
  have aux (n : ℕ) : ∀ u v, Banned Φ d n ∅ u → Banned Φ d n ∅ v := by
    induction n with
    | zero => simp [Banned]
    | succ n ih =>
      intro u v h
      rcases h with h | ⟨K, inst, k, f, hf, loc, ne⟩
      · exact Or.inl (ih u v h)
      exact Or.inr ⟨K, inst, k, f, hf, loc, fun h0 => ne ((loc u v (by simp [Agree])).trans h0)⟩
  exact E.survives laws r ∅ (by simp) 0 (by simp [Good]) (aux r w _ b)

end PlatosKey
