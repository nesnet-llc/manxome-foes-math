module

public import PlatosKey.Reuse.Main
public import PlatosKey.Integer.Main

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! The proof rules subsume the original modular identities. Degree d in the
companion paper counts only multipliers. Here the total budget is d+3. -/

variable {V R : Type} [CommRing R] {Φ : Finset (Clause V)}
  {B E : Finset (Block V)} {c u : Block V} {d : ℕ} {f : Word V → R}

theorem reuse (more : B ⊆ E) (ctx : ∀ x, u.hit x → c.hit x) (h : Derive Φ B c d f) :
    Derive Φ E u d f := by
  induction h with
  | seed kn n loc imp =>
    exact .seed (Or.imp_right (fun b => more b) kn) n loc (fun x hu => imp x (ctx x hu))
  | add _ _ a b => exact .add a b
  | mul _ l a ih => exact .mul ih l a
  | change _ n a b e ih => exact .change ih n a b e
  | linear a z p _ ih => exact .linear a z p ih

theorem sum_rule {I : Type} (s : Finset I) (g : I → Word V → R) (non : Φ.Nonempty)
    (h : ∀ i ∈ s, Derive Φ B c d (g i)) :
    Derive Φ B c d (fun w => ∑ i ∈ s, g i w) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := non
    simp only [sum_empty]
    exact .seed (t := ∅) (.inl ⟨a,ha,rfl⟩) (by simp) (fun _ _ _ => rfl)
      (fun _ _ ne => False.elim (ne rfl))
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem span [Fintype V] (non : Φ.Nonempty) (h : Integer.Span Φ d f) :
    Derive Φ B c (d+3) f := by
  obtain ⟨a,bd,eq⟩ := h
  let g := fun (q : Clause V) (s : Finset V) (w : Word V) =>
    a q s * (Integer.mon R w s * failVal R q w)
  have ef : f = fun w => ∑ q ∈ Φ, ∑ s, g q s w := by
    funext w
    rw [← eq w,Integer.combine_word]
  rw [ef]
  apply sum_rule Φ (fun q w => ∑ s, g q s w) non
  intro q hq
  apply sum_rule univ (g q) non
  intro s _
  by_cases le : s.card ≤ d
  · apply Derive.seed (t := s ∪ q.vars) (.inl ⟨q,hq,rfl⟩)
    · exact (card_union_le _ _).trans (Nat.add_le_add le q.three.le)
    · intro x y e
      have m : (∀ i ∈ s, x i = true) ↔ (∀ i ∈ s, y i = true) :=
        forall_congr' fun i => forall_congr' fun hi => by rw [e _ (mem_union_left _ hi)]
      have n : q.fails x ↔ q.fails y :=
        forall_congr' fun i => forall_congr' fun hi => by rw [e i (mem_union_right _ hi)]
      simp only [g,Integer.mon,failVal,m,n]
      split_ifs <;> rfl
    · intro x _ nz
      change q.fails x
      by_contra no
      exact nz (by simp [g,failVal,no])
  · have z := bd q hq s (lt_of_not_ge le)
    exact .seed (t := ∅) (.inl ⟨q,hq,rfl⟩) (by simp) (by intro x y _; simp [g,z])
      (by intro x _ n; simp [g,z] at n)

theorem present (h : ¬Satisfiable Φ) : Φ.Nonempty := by
  by_contra! no
  exact h ⟨fun _ => false, by simp [no]⟩

theorem direct [Fintype V] (h : Integer.Refutation Φ d) :
    Refutes Φ (d+3) {bot V} := by
  have sz := present (Integer.sound h)
  obtain ⟨q,_,b,nb,hb⟩ := h
  exact ⟨Run.nil.step ⟨ZMod q,inferInstance,b,nb,span sz (Integer.coeff_iff.mp hb)⟩,mem_singleton_self _⟩

def unit (v : V) (b : Bool) : Block V := ⟨{v},fun _ => b⟩

theorem learn_bit [Fintype V] [Nontrivial R] {v : V} {b : Bool} (non : Φ.Nonempty)
    (h : Integer.Span Φ 2 (fun w => Integer.flag R b (w v))) :
    Learn Φ 5 B (unit v b) := by
  let g := fun w : Word V => Integer.flag R b (w v)
  let z := fun w => 1 - g w
  obtain ⟨a,ha⟩ := non
  have p : Derive Φ B (unit v b) 5 g := span ⟨a,ha⟩ h
  have r : Derive Φ B (unit v b) 5 z := by
    apply Derive.seed (t := {v}) (.inl ⟨a,ha,rfl⟩) (by simp)
    · intro x y e
      simp [z,g,e v (mem_singleton_self _)]
    · intro w hw ne
      have e : w v = b := hw v (mem_singleton_self _)
      simp [z,g,Integer.flag,e] at ne
  have eq : g+z = fun _ => 1 := by ext; simp [z]
  exact ⟨R,inferInstance,1,one_ne_zero,eq ▸ p.add r⟩

theorem split_three [Fintype V] {v : V} (h : Integer.Split Φ v) :
    ∃ B, Refutes Φ 5 B ∧ B.card ≤ 3 := by
  have non := present h.unsat
  have a : Run Φ 5 {unit v false} := Run.nil.step (learn_bit non h.1)
  have b : Run Φ 5 {unit v true,unit v false} := a.step (learn_bit non h.2)
  have q : Learn Φ 5 {unit v true,unit v false} (bot V) := by
    apply resolve (by decide) v (a := unit v false) (b := unit v true) (.inr (by simp)) (.inr (by simp))
    · intro w _ e; simp [unit,Block.hit,e]
    · intro w _ e; simp [unit,Block.hit,e]
  exact ⟨_,⟨b.step q,mem_insert_self ..⟩,(card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))⟩

theorem separation (d : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (B : Finset (Block V)),
      ¬Integer.Refutation Φ d ∧ Refutes Φ 5 B ∧ B.card ≤ 3 := by
  obtain ⟨V,inst,Φ,v,_,_,_,hard,_,split,_⟩ := Integer.separation d
  obtain ⟨B,r,n⟩ := split_three split
  exact ⟨V,inst,Φ,B,hard,r,n⟩

end
end PlatosKey.Reuse
