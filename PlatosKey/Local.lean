module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.Ring

/-!
# Extending compatible local evaluations

Only additivity is needed. No extension is required to be positive.
Each input coordinate has one owner. A context exposes every coordinate
owned by any of its members.
-/

@[expose] public section

namespace PlatosKey

open Finset

variable {V A K : Type}

/-- Two words agree on all coordinates owned by the given context. -/
def Agree (owner : V → A) (s : Finset A) (x y : V → Bool) : Prop :=
  ∀ v, owner v ∈ s → x v = y v

def Reads (owner : V → A) (s : Finset A) (f : (V → Bool) → K) : Prop :=
  ∀ x y, Agree owner s x y → f x = f y

theorem Reads.mono {o : V → A} {s t : Finset A} {f : (V → Bool) → K}
    (h : Reads o s f) (hst : s ⊆ t) : Reads o t f :=
  fun x y e => h x y (fun v hv => e v (hst hv))

variable [Field K]

/-- A normalized additive evaluation. Scalars can be absorbed into local functions. -/
structure Mean (X K : Type) [Field K] where
  eval : (X → K) → K
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  const : ∀ c, eval (fun _ => c) = c

def Mean.map {X Y : Type} (m : Mean X K) (g : X → Y) : Mean Y K where
  eval f := m.eval (fun x => f (g x))
  add _ _ := m.add _ _
  const := m.const

theorem Mean.sub {X : Type} (m : Mean X K) (f g : X → K) :
    m.eval (fun x => f x - g x) = m.eval f - m.eval g := by
  apply eq_sub_iff_add_eq.mpr
  rw [← m.add]
  simp

theorem Mean.sum {X ι : Type} (m : Mean X K) (s : Finset ι) (f : ι → X → K) :
    m.eval (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, m.eval (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using m.const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (m.add _ _).trans (congrArg (m.eval (f i) + ·) ih)

section Glue
variable [DecidableEq A] {o : V → A}

def mask (o : V → A) (s : Finset A) (x : V → Bool) : V → Bool :=
  fun v => if o v ∈ s then x v else false

private def repair (o : V → A) (s : Finset A) (m n : Mean (V → Bool) K) :
    Mean (V → Bool) K where
  eval f := m.eval f + n.eval (f ∘ mask o s) - m.eval (f ∘ mask o s)
  add f g := by
    simp only [Function.comp_def, m.add, n.add]
    ring
  const c := by simp [Function.comp_def, m.const, n.const]

/-- Glue compatible marginals of a downward-closed cover. The repair for a
maximal context preserves every other marginal by consistency on the intersection. -/
theorem glue (ss : Finset (Finset A))
    (down : ∀ s ∈ ss, ∀ t ⊆ s, t ∈ ss)
    (m : Finset A → Mean (V → Bool) K)
    (comp : ∀ s ∈ ss, ∀ t ⊆ s, ∀ f, Reads o t f → (m s).eval f = (m t).eval f) :
    ∃ n : Mean (V → Bool) K, ∀ s ∈ ss, ∀ f, Reads o s f → n.eval f = (m s).eval f := by
  classical
  induction ss using Finset.strongInductionOn with
  | _ ss ih =>
    rcases ss.eq_empty_or_nonempty with h|h
    · exact ⟨m ∅, by simp [h]⟩
    obtain ⟨s, hs, hmax⟩ := ss.exists_max_image Finset.card h
    have down' : ∀ t ∈ ss.erase s, ∀ u ⊆ t, u ∈ ss.erase s := by
      intro t ht u hu
      obtain ⟨hne, ht0⟩ := mem_erase.mp ht
      refine mem_erase.mpr ⟨?_, down t ht0 u hu⟩
      rintro rfl
      exact hne (eq_of_subset_of_card_le hu (hmax t ht0)).symm
    obtain ⟨n, hn⟩ := ih _ (erase_ssubset hs) down' (fun t ht => comp t (mem_of_mem_erase ht))
    refine ⟨repair o s n (m s), ?_⟩
    intro t ht f hf
    change n.eval f + (m s).eval (f ∘ mask o s) - n.eval (f ∘ mask o s) = _
    by_cases e : t = s
    · subst t
      have hmask : f ∘ mask o s = f := by
        funext x
        exact hf _ _ (fun v hv => by simp [mask, hv])
      rw [hmask]
      ring
    · have hte := mem_erase.mpr ⟨e, ht⟩
      have hr : Reads o (s ∩ t) (f ∘ mask o s) := by
        intro x y hxy
        apply hf
        intro v hv
        by_cases hv' : o v ∈ s
        · simp [mask, hv', hxy v (mem_inter.mpr ⟨hv', hv⟩)]
        · simp [mask, hv']
      rw [hn t hte f hf, comp s hs (s ∩ t) inter_subset_left _ hr,
        hn _ (down' t hte _ inter_subset_right) _ hr, add_sub_cancel_right]

theorem glueWidth [Fintype A] (d : ℕ) (m : Finset A → Mean (V → Bool) K)
    (comp : ∀ s : Finset A, s.card ≤ d → ∀ t ⊆ s, ∀ f, Reads o t f →
      (m s).eval f = (m t).eval f) :
    ∃ n : Mean (V → Bool) K, ∀ s : Finset A, s.card ≤ d →
      ∀ f, Reads o s f → n.eval f = (m s).eval f := by
  let ss := univ.filter (fun s : Finset A => s.card ≤ d)
  have mem (s : Finset A) : s ∈ ss ↔ s.card ≤ d := by simp [ss]
  obtain ⟨n, hn⟩ := glue (o := o) ss
    (fun s hs t ht => (mem _).mpr ((card_le_card ht).trans ((mem s).mp hs))) m
    (fun s hs => comp _ ((mem s).mp hs))
  exact ⟨n, fun s hs => hn s ((mem s).mpr hs)⟩

end Glue

end PlatosKey
