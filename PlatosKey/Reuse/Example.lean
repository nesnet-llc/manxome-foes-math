module

public import PlatosKey.Reuse.Canonical

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Four learned clauses. One modular deduction is shared by two other
deductions in different rings. Each of the eight input clauses is strict. -/
namespace Example

abbrev V := Fin 4

def left (a b : Bool) : Clause V :=
  ⟨{0,1,2},by decide, fun i => if i = 1 then a else if i = 2 then b else false⟩

def right (a b : Bool) : Clause V :=
  ⟨{0,2,3},by decide, fun i => if i = 3 then a else if i = 2 then b else true⟩

def formula := (univ.image (Function.uncurry left)) ∪ (univ.image (Function.uncurry right))

def cell (a b : Bool) (w : Word V) : ZMod 2 := if w 1 = a ∧ w 2 = b then 1 else 0

theorem first : Learn formula 2 ∅ (unit 0 false) := by
  have p (a b : Bool) : Derive formula ∅ (unit 0 false) 2 (cell a b) := by
    have mem : left a b ∈ formula :=
      mem_union_left _ (mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩)
    apply Derive.seed (t := {1,2}) (.inl ⟨_,mem,rfl⟩) (by decide)
    · intro x y e
      simp [cell,e 1 (by simp),e 2 (by simp)]
    · intro w h ne
      have hx : w 0 = false := h 0 (mem_singleton_self _)
      have ht : w 1 = a ∧ w 2 = b := by
        by_contra no
        simp [cell,no] at ne
      simp [Block.hit,input,left,hx,ht]
  have all := ((p false false).add (p false true)).add ((p true false).add (p true true))
  have eq : cell false false + cell false true + (cell true false + cell true true) = fun _ => 1 := by
    ext w; cases a : w 1 <;> cases b : w 2 <;> simp [cell,a,b]
  exact ⟨ZMod 2,inferInstance,1,one_ne_zero,eq ▸ all⟩

theorem branch (q : ℕ) [Nontrivial (ZMod q)] {B : Finset (Block V)}
    (prev : unit 0 false ∈ B) (a : Bool) : Learn formula 2 B (unit 3 a) := by
  let base := fun w : Word V => if w 0 then (0 : ZMod q) else 1
  let side := fun b (w : Word V) => if w 0 = true ∧ w 2 = b then (1 : ZMod q) else 0
  have u : Derive formula B (unit 3 a) 2 base := by
    apply Derive.seed (t := {0}) (.inr prev) (by decide)
    · intro x y e; simp [base,e 0 (by simp)]
    · intro w _ n
      cases x : w 0 <;> simp_all [base,Block.hit,unit]
  have v (b) : Derive formula B (unit 3 a) 2 (side b) := by
    have mem : right a b ∈ formula :=
      mem_union_right _ (mem_image.mpr ⟨(a,b),mem_univ _,rfl⟩)
    apply Derive.seed (t := {0,2}) (.inl ⟨_,mem,rfl⟩) (by decide)
    · intro x y e; simp [side,e 0 (by simp),e 2 (by simp)]
    · intro w h ne
      have ht : w 3 = a := h 3 (mem_singleton_self _)
      have hz : w 0 = true ∧ w 2 = b := by
        by_contra no
        simp [side,no] at ne
      simp [Block.hit,input,right,ht,hz]
  have eq : base + (side false + side true) = fun _ => 1 := by
    ext w; cases x : w 0 <;> cases y : w 2 <;> simp [base,side,x,y]
  exact ⟨ZMod q,inferInstance,1,one_ne_zero,eq ▸ u.add ((v false).add (v true))⟩

theorem shared : ∃ B, Refutes formula 2 B ∧ cost B ≤ 4 := by
  have p := Run.nil.step first
  have l := p.step (branch 3 (mem_insert_self ..) false)
  have six : Fact (1 < (6 : ℕ)) := ⟨by decide⟩
  have r := l.step (branch 6 (mem_insert_of_mem (mem_insert_self ..)) true)
  have z : Learn formula 2 {unit 3 true, unit 3 false, unit 0 false} (bot V) := by
    apply resolve (by decide) 3 (a := unit 3 false) (b := unit 3 true) (.inr (by simp)) (.inr (by simp))
    · intro w _ h; simp [unit,Block.hit,h]
    · intro w _ h; simp [unit,Block.hit,h]
  refine ⟨_,⟨r.step z,mem_insert_self ..⟩,card_image_le.trans ?_⟩
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))))

end Example

end
end PlatosKey.Reuse
