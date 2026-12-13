module

public import PlatosKey.Reuse.Count
public import PlatosKey.Certificate

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! A strict 3-CNF implementation. Boundary bits force a transition, and
each transition forces an occupancy bit. Every variable has just one owner. -/
variable {P H V I : Type} [Fintype V] [Fintype I] [Fintype P] [Fintype H]

omit [Fintype P] [Fintype H] in
theorem compile (e : View V P H) (ok : I → Word V → Prop)
    (size : 3 ≤ Fintype.card V)
    (loc : ∀ i, ∃ s : Finset V, s.card ≤ 3 ∧ Reads id s (ok i))
    (legal : ∀ i, ∃ s : Finset P, s.card ≤ 3 ∧ ∀ x, Set.InjOn x ↑s → ok i (e.word x))
    (no : ∀ w, (∀ i, ok i w) → False) :
    ∃ Φ : Finset (Clause V), Φ.card ≤ 8 * Fintype.card I ∧ Encodes Φ e ∧ ¬Satisfiable Φ := by
  have one (i : I) : ∃ F : Finset (Clause V), F.card ≤ 8 ∧ Encodes F e ∧
      ∀ w, (∀ c ∈ F, ¬c.fails w) → ok i w := by
    obtain ⟨s,n,rd⟩ := loc i
    let f := fun w => if ok i w then (0 : ℤ) else 1
    have a : Reads id s f := fun x y h => by simp only [f,rd x y h]
    obtain ⟨F,hF,v,wt⟩ := Cost.table (ok := ok) (f := f)
      ⟨univ,by simpa⟩ i s n a (by intro w h; simp [f,h])
    refine ⟨F,by simpa using hF,?_,?_⟩
    · intro c hc
      obtain ⟨j,valid⟩ := v c hc
      obtain ⟨t,nt,hj⟩ := legal j
      exact ⟨t,nt,fun x hx => valid _ (hj x hx)⟩
    · intro w sat
      obtain ⟨k,eq⟩ := wt
      by_contra bad
      have z := eq w
      rw [sum_eq_zero (fun c hc => by simp [failVal,sat c hc])] at z
      simp [f,bad] at z
  choose F card enc prop using one
  refine ⟨univ.biUnion F, ?_,?_,?_⟩
  · apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i : I, 8 := sum_le_sum (fun i _ => card i)
      _ = _ := by simp [Nat.mul_comm]
  · intro c hc
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hc
    exact enc i _ h
  · rintro ⟨w,h⟩
    exact no w (fun i => prop i w (fun c hc => h c (mem_biUnion.mpr ⟨i,mem_univ _,hc⟩)))

namespace PHP
abbrev Row (m : ℕ) := Fin (m+1)
abbrev Hole (m : ℕ) := Fin m
abbrev Bit (m : ℕ) := (Row m × (Row m ⊕ Hole m)) ⊕ Bool
abbrev TestId (m : ℕ) := (Row m × Bool) ⊕ (Row m × Hole m) ⊕ (Row m × Row m × Hole m)
variable {m : ℕ}

def edge (i j : Row m) : Bit m := .inl (i,.inl j)
def flag (i : Row m) (j : Hole m) : Bit m := .inl (i,.inr j)

def layout (m : ℕ) : View (Bit m) (Row m) (Hole m) where
  owner
    | .inl (i,_) => i
    | .inr _ => 0
  read
    | .inl (_,.inl j), h => decide (h.val < j.val)
    | .inl (_,.inr j), h => decide (h = j)
    | .inr _, _ => false

def rule : TestId m → Word (Bit m) → Prop
  | .inl (i,false), w => w (edge i 0) = false
  | .inl (i,true), w => w (edge i (Fin.last m)) = true
  | .inr (.inl (i,h)), w =>
    w (edge i h.castSucc) = false → w (edge i h.succ) = true → w (flag i h) = true
  | .inr (.inr (i,j,h)), w => w (flag i h) = true → w (flag j h) = true → i = j

theorem local_rule (z : TestId m) : ∃ s : Finset (Bit m), s.card ≤ 3 ∧ Reads id s (rule z) := by
  rcases z with ⟨i,_|_⟩ | ⟨i,h⟩ | ⟨i,j,h⟩
  · exact ⟨{edge i 0},by simp,fun x y e => by simp [rule,e (edge i 0) (by simp)]⟩
  · exact ⟨{edge i (Fin.last m)},by simp,fun x y e => by simp [rule,e (edge i (Fin.last m)) (by simp)]⟩
  · refine ⟨{edge i h.castSucc,edge i h.succ,flag i h},?_,?_⟩
    · exact (card_insert_le _ _).trans (Nat.succ_le_succ
        ((card_insert_le _ _).trans (by simp)))
    · intro x y e
      simp only [rule,e (edge i h.castSucc) (by simp),e (edge i h.succ) (by simp),e (flag i h) (by simp)]
  · refine ⟨{flag i h,flag j h}, (card_insert_le _ _).trans (by simp),?_⟩
    intro x y e
    simp only [rule,e (flag i h) (by simp),e (flag j h) (by simp)]

theorem legal_rule (z : TestId m) : ∃ s : Finset (Row m), s.card ≤ 3 ∧
    ∀ x, Set.InjOn x ↑s → rule z ((layout m).word x) := by
  rcases z with ⟨i,_|_⟩ | ⟨i,h⟩ | ⟨i,j,h⟩
  · exact ⟨∅,by simp,fun _ _ => by simp [rule,View.word,layout,edge]⟩
  · exact ⟨∅,by simp,fun x _ => by simp [rule,View.word,layout,edge,(x i).isLt]⟩
  · refine ⟨∅,by simp,fun x _ => ?_⟩
    simp [rule,View.word,layout,edge,flag]
    intro lo hi
    exact Fin.ext (by omega)
  · refine ⟨{i,j}, (card_insert_le _ _).trans (by simp),fun x inj => ?_⟩
    simp [rule,View.word,layout,flag]
    intro a b
    exact inj (by simp) (by simp) (a.trans b.symm)

theorem impossible (w : Word (Bit m)) (ok : ∀ z, rule z w) : False := by
  have each (i : Row m) : ∃ h, w (flag i h) = true := by
    by_contra! no
    have walk (k : ℕ) (hk : k ≤ m) : w (edge i ⟨k,by omega⟩) = false := by
      induction k with
      | zero => exact ok (.inl (i,false))
      | succ k ih =>
        let h : Hole m := ⟨k,by omega⟩
        change w (edge i h.succ) = false
        cases e : w (edge i h.succ) with
        | false => rfl
        | true =>
          have yes : w (flag i h) = true :=
            ok (.inr (.inl (i,h))) (ih (by omega)) e
          simp [no] at yes
    have last : w (edge i (Fin.last m)) = true := ok (.inl (i,true))
    exact Bool.false_ne_true ((walk m le_rfl).symm.trans last)
  choose a ha using each
  have inj : Function.Injective a := by
    intro i j e
    exact ok (.inr (.inr (i,j,a i))) (ha i) (by rw [e]; exact ha j)
  have n := Fintype.card_le_of_injective a inj
  simp [Row,Hole] at n

def bits (m : ℕ) := (m+1)*(m+1+m)+2
def tests (m : ℕ) := (m+1)*2 + ((m+1)*m + (m+1)*((m+1)*m))

theorem num_bits (m) : Fintype.card (Bit m) = bits m := by
  simp [Bit,Row,Hole,bits]

theorem num_tests (m) : Fintype.card (TestId m) = tests m := by
  simp [TestId,Row,Hole,tests]

theorem instance_exists (m : ℕ) : ∃ Φ : Finset (Clause (Bit m)), Φ.card ≤ 8 * tests m ∧
    Encodes Φ (layout m) ∧ ¬Satisfiable Φ := by
  rw [← num_tests]
  apply compile _ rule _ local_rule legal_rule impossible
  rw [num_bits,bits,Nat.add_mul,Nat.one_mul]
  omega

end PHP

end
end PlatosKey.Reuse
