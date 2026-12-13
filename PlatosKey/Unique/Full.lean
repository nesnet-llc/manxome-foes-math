module

public import PlatosKey.Unique.Eigen

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! The restriction is on degree. At full degree, a truth table proof
works for any uniquely satisfiable formula on a nonempty variable set. -/
variable {V P K : Type} [Fintype V] [Nonempty V] [Field K]
  {Φ : Finset (Clause V)} {plant : Word V}

theorem full (unique : ∀ w, Model Φ w ↔ w = plant)
    (f : Word V → K) (h : f plant = 0) : Proves Φ (Fintype.card V) f := by
  have ne : Φ.Nonempty := by
    by_contra! e
    have m : Model Φ (fun i => !(plant i)) := by simp [Model,e]
    have u := congrFun ((unique _).mp m) (Classical.arbitrary V)
    simp at u
  let g := fun (x w : Word V) => if w = x then f x else 0
  let D := Derive Φ ∅ (bot V) (Fintype.card V) (R := K)
  have each (x) : D (g x) := by
    have pick : ∃ c ∈ Φ, f x ≠ 0 → c.fails x := by
      by_cases z : f x = 0
      · obtain ⟨c,hc⟩ := ne
        exact ⟨c,hc,by simp [z]⟩
      have m : ¬ Model Φ x := fun m => z (((unique x).mp m).symm ▸ h)
      unfold Model at m
      push Not at m
      obtain ⟨c,hc,b⟩ := m
      exact ⟨c,hc,fun _ => b⟩
    obtain ⟨c,hc,b⟩ := pick
    refine .seed (b := input c) (.inl ⟨c,hc,rfl⟩) (t := univ) (by simp)
      (fun x y e => congrArg _ (funext fun i => e i (mem_univ _))) ?_
    intro w _ live
    by_cases a : w = x
    · subst w
      exact b (by simpa [g] using live)
    · simp [g,a] at live
  have all (s : Finset (Word V)) : D (∑ x ∈ s, g x) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨c,hc⟩ := ne
      rw [sum_empty]
      exact .seed (b := input c) (.inl ⟨c,hc,rfl⟩) (t := ∅) (by simp)
        (fun _ _ _ => rfl) (fun _ _ e => False.elim (e rfl))
    | @insert x s hx ih =>
      rw [sum_insert hx]
      exact (each x).add ih
  have eq : ∑ x, g x = f := by ext w; simp [sum_apply,g]
  exact ⟨∅,.nil,by simp [Short],eq ▸ all univ⟩

def label (K : Type) [Field K] (z : Word P) (p : P) : K := if z p then 1 else 0

theorem separates (K : Type) [Field K] : Function.Injective (label (P := P) K) := by
  intro z w e
  funext p
  have u := congrFun e p
  cases a : z p <;> cases b : w p <;> simp_all [label]

def scalar (K : Type) [Field K] (z : Word P) (p : P) (_ _ : Unit) := label K z p

theorem exact_signal (K : Type) [Field K] (sel : P → V)
    (unique : ∀ w, Model Φ w ↔ w = plant) :
    Signal Φ sel plant (Fintype.card V)
      (pencil (scalar K (plant ∘ sel)) (label K)) (fun _ _ => 1) ∧
    ∀ z, Accepts (pencil (scalar K (plant ∘ sel)) (label K)) z ↔ z = plant ∘ sel := by
  refine ⟨⟨fun _ => .one (s := ∅) (fun _ _ _ => rfl) (by simp),
    ⟨(),one_ne_zero⟩,fun j => full unique _ (by simp [pencil,scalar])⟩,fun z => ?_⟩
  constructor
  · rintro ⟨v,n,h⟩
    have u : v () ≠ 0 := fun e => n (by ext i; cases i; exact e)
    apply separates K
    funext p
    have b := h (p,())
    simp [pencil,scalar,u] at b
    exact (sub_eq_zero.mp b).symm
  · rintro rfl
    exact ⟨fun _ => 1,fun e => one_ne_zero (congrFun e ()),by simp [pencil,scalar]⟩

end
end PlatosKey.Unique
