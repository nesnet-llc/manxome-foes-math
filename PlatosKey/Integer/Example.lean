module

public import PlatosKey.Integer.Algebra

@[expose] public section

namespace PlatosKey.Integer.Example
open Finset
noncomputable section

/-! # A four-bit example with minimum degree exactly one -/

abbrev Bit := Fin 4

def word (a b c e : Bool) : Word Bit
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => e

def edge (i : Bit) (a b c e : Bool) : Clause Bit where
  vars := univ.erase i
  three := by rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  pattern := word a b c e

/-- Each pair is an edge in the Boolean cube. Bit zero changes fastest. -/
def nine : List (Clause Bit) := [
  edge 0 false false false false, -- 0, 1
  edge 1 false false false false, -- 0, 2
  edge 2 true  true  false false, -- 3, 7
  edge 0 false false true  false, -- 4, 5
  edge 0 false true  true  false, -- 6, 7
  edge 0 false false false true,  -- 8, 9
  edge 0 false true  false true,  -- 10, 11
  edge 0 false false true  true,  -- 12, 13
  edge 0 false true  true  true]  -- 14, 15

open scoped Classical in
def formula := nine.toFinset

lemma mem (c : Clause Bit) : c ∈ formula ↔ c ∈ nine := by
  classical
  exact List.mem_toFinset

def hits (c : Clause Bit) (w : Word Bit) : Bool :=
  decide (∀ i ∈ c.vars, w i = c.pattern i)

lemma hits_iff (c : Clause Bit) (w : Word Bit) : hits c w = true ↔ c.fails w :=
  decide_eq_true_iff

theorem unsat : ¬Satisfiable formula := by
  have cover : ∀ a b c e : Bool, nine.any (fun r => hits r (word a b c e)) = true := by
    decide
  rintro ⟨w,hw⟩
  have eta : word (w 0) (w 1) (w 2) (w 3) = w := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 => rfl
  obtain ⟨c,hc,h⟩ := List.any_eq_true.mp (cover (w 0) (w 1) (w 2) (w 3))
  rw [eta] at h
  exact hw c ((mem c).mpr hc) ((hits_iff c w).mp h)

def z := word false false false false
def a := word true false false false
def b := word false true false false

lemma cancel (c : Clause Bit) (hc : c ∈ formula) :
    failVal ℤ c a + failVal ℤ c b - failVal ℤ c z = 0 := by
  have test : nine.all (fun r => decide
      ((hits r a).toNat + (hits r b).toNat = (hits r z).toNat)) = true := by decide
  have e := of_decide_eq_true ((List.all_eq_true.mp test) c ((mem c).mp hc))
  have eq (w : Word Bit) : failVal ℤ c w = ((hits c w).toNat : ℤ) := by
    rw [failVal]
    by_cases h : c.fails w
    · simp [h,(hits_iff c w).mpr h]
    · have f : hits c w = false := Bool.eq_false_iff.mpr (mt (hits_iff c w).mp h)
      simp [h,f]
  rw [eq,eq,eq,← Nat.cast_add, e, sub_self]

theorem point : ∃ y, Point formula 0 y := by
  refine ⟨fun s => mon ℤ a s + mon ℤ b s - mon ℤ z s, by simp, ?_⟩
  intro c hc s hs
  have h : s = ∅ := card_eq_zero.mp (by omega)
  subst s
  have e : momentRow c ∅ (fun s => mon ℤ a s + mon ℤ b s - mon ℤ z s) =
      momentRow c ∅ (mon ℤ a) + momentRow c ∅ (mon ℤ b) - momentRow c ∅ (mon ℤ z) := by
    simp only [momentRow, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [e]
  simpa [row_word] using cancel c hc

theorem exact_degree : ¬Satisfiable formula ∧ ¬Refutation formula 0 ∧ Refutation formula 1 := by
  obtain ⟨_,hy⟩ := point
  exact ⟨unsat,hy.blocks,by simpa [Bit] using (complete_iff.mpr unsat)⟩

end
end PlatosKey.Integer.Example
