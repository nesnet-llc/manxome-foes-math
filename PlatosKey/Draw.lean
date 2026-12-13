module

public import PlatosKey.Stars

@[expose] public section

namespace PlatosKey
open Finset

/-! # Sampling without replacement over a field

Both orientations use the row denominator. Commutation is an algebraic
identity even for a zero denominator. Normalization is proved separately
on states for which both pool sizes are equal and nonzero in the field. -/

namespace Draw

structure State (I J R : Type) where
  left : Finset I
  right : Finset J
  data : Grid I J R

variable {I J R K : Type} [DecidableEq I] [DecidableEq J] [CommRing R] [Field K]
abbrev Test (I J R K : Type) := State I J R → K

def hit (s : State I J R) (i : I) (j : J) : State I J R :=
  ⟨s.left.erase i, s.right.erase j, s.data + spike i j 1⟩

theorem hit_swap (s : State I J R) (i a : I) (j b : J) :
    hit (hit s i j) a b = hit (hit s a b) i j := by
  simp only [hit, erase_right_comm, add_right_comm s.data]

def L (i : I) (f : Test I J R K) (s : State I J R) : K :=
  if i ∈ s.left then (∑ j ∈ s.right, f (hit s i j)) / s.left.card else f s

def C (j : J) (f : Test I J R K) (s : State I J R) : K :=
  if j ∈ s.right then (∑ i ∈ s.left, f (hit s i j)) / s.left.card else f s

def step : I ⊕ J → Test I J R K → Test I J R K
  | .inl i => L i
  | .inr j => C j

private lemma offdiag {A : Type} [DecidableEq A] (s : Finset A) (f : A → A → K) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = ∑ j ∈ s, ∑ i ∈ s.erase j, f i j := by
  have split (i : A) : s.erase i = s.filter (· ≠ i) := by ext; simp [and_comm]
  simp only [split, sum_filter]
  rw [sum_comm]
  simp [ne_comm]

theorem left_comm (f : Test I J R K) (i a : I) (s : State I J R) :
    L i (L a f) s = L a (L i f) s := by
  by_cases e : i = a
  · rw [e]
  by_cases hi : i ∈ s.left <;> by_cases ha : a ∈ s.left
  · simp only [L, hi, ha, ite_true]
    simp only [show ∀ (u : I) v, (hit s u v).left = s.left.erase u from fun _ _ => rfl,
      show ∀ (u : I) v, (hit s u v).right = s.right.erase v from fun _ _ => rfl,
      mem_erase, hi, ha, ne_eq, e, Ne.symm e, not_false_eq_true, and_self, ite_true,
      card_erase_of_mem hi, card_erase_of_mem ha, ← sum_div]
    rw [offdiag]
    simp only [hit_swap s i a]
  all_goals
    simp [L, hi, ha, hit, e, Ne.symm e]

theorem right_comm (f : Test I J R K) (j b : J) (s : State I J R) :
    C j (C b f) s = C b (C j f) s := by
  by_cases e : j = b
  · rw [e]
  by_cases hj : j ∈ s.right <;> by_cases hb : b ∈ s.right
  · simp only [C, hj, hb, ite_true]
    simp only [show ∀ (u : I) v, (hit s u v).left = s.left.erase u from fun _ _ => rfl,
      show ∀ (u : I) v, (hit s u v).right = s.right.erase v from fun _ _ => rfl,
      mem_erase, hj, hb, ne_eq, e, Ne.symm e, not_false_eq_true, and_self, ite_true]
    have eq (a : I) (ha : a ∈ s.left) :
        (s.left.erase a).card = s.left.card - 1 := card_erase_of_mem ha
    simp only [Finset.sum_congr rfl (fun i hi => congrArg
      (fun n : ℕ => (∑ a ∈ s.left.erase i, f (hit (hit s i j) a b)) / n) (eq i hi)),
      Finset.sum_congr rfl (fun i hi => congrArg
      (fun n : ℕ => (∑ a ∈ s.left.erase i, f (hit (hit s i b) a j)) / n) (eq i hi)),
      ← sum_div]
    rw [offdiag]
    simp only [hit_swap s _ _ j b]
  all_goals
    simp [C, hj, hb, hit, e, Ne.symm e]

theorem mixed_comm (f : Test I J R K) (i : I) (j : J) (s : State I J R) :
    L i (C j f) s = C j (L i f) s := by
  by_cases hi : i ∈ s.left <;> by_cases hj : j ∈ s.right
  · conv_rhs => rw [C, ite_eq_left hj]
    rw [L, ite_eq_left hi, ← sum_erase_add _ _ hj, ← sum_erase_add _ _ hi]
    have h1 (b) (hb : b ∈ s.right.erase j) :
        C j f (hit s i b) =
          (∑ a ∈ s.left.erase i, f (hit (hit s i b) a j)) / (↑(s.left.card - 1) : K) := by
      have h : j ∈ (hit s i b).right := mem_erase.mpr ⟨(mem_erase.mp hb).1.symm, hj⟩
      rw [C, ite_eq_left h, ← card_erase_of_mem hi]
      rfl
    have h2 (a) (ha : a ∈ s.left.erase i) :
        L i f (hit s a j) =
          (∑ b ∈ s.right.erase j, f (hit (hit s i b) a j)) / (↑(s.left.card - 1) : K) := by
      have h : i ∈ (hit s a j).left := mem_erase.mpr ⟨(mem_erase.mp ha).1.symm, hi⟩
      rw [L, ite_eq_left h, ← card_erase_of_mem (mem_erase.mp ha).2]
      simp only [hit_swap s i a]
      rfl
    rw [sum_congr rfl h1, sum_congr rfl h2, ← sum_div, ← sum_div, sum_comm]
    simp [L, C, hit]
  all_goals
    simp [L, C, hit, hi, hj]

def run (xs : List (I ⊕ J)) (f : Test I J R K) : Test I J R K :=
  xs.foldr step f

theorem perm {xs ys : List (I ⊕ J)} (h : xs.Perm ys) (f : Test I J R K) :
    run xs f = run ys f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (step a) ih
  | swap a b xs =>
    funext s
    cases a <;> cases b
    · apply left_comm
    · exact (mixed_comm _ _ _ _).symm
    · apply mixed_comm
    · apply right_comm
  | trans _ _ ih jh => exact ih.trans jh

theorem run_add (xs : List (I ⊕ J)) (f g : Test I J R K) :
    run xs (fun s => f s + g s) = fun s => run xs f s + run xs g s := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change step a (run xs _) = _
    rw [ih]
    funext s
    cases a <;> simp [run, step, L, C, sum_add_distrib, add_div] <;> split <;> rfl

end Draw

end PlatosKey
