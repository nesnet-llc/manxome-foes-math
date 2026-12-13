module

public import PlatosKey.Unique.Split
public import PlatosKey.Unique.Support

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Even parity at every right vertex gives a large binary code. A
nonempty support has no private check, so expansion gives distance. -/
variable {P Q : Type} [Fintype P] [Fintype Q]

def digit (b : Bool) : ZMod 2 := if b then 1 else 0
def unpack (v : ZMod 2) : Bool := decide (v = 1)
theorem unpack_digit : ∀ b, unpack (digit b) = b := by decide
theorem digit_unpack : ∀ v, digit (unpack v) = v := by decide
theorem xor_eq : ∀ a b, digit (a ^^ b) = digit a - digit b := by decide

def syndrome (A : Graph P Q) (z : Word P) (j : Q) :=
  ∑ i ∈ rows A j, digit (z i)

def code (A : Graph P Q) := univ.filter (fun z => syndrome A z = 0)

variable {A : Graph P Q}

theorem mem_code {z : Word P} : z ∈ code A ↔ syndrome A z = 0 := by simp [code]

theorem zero_code (A : Graph P Q) : (fun _ => false) ∈ code A := by
  apply mem_code.mpr
  funext j
  simp [syndrome,digit]

theorem difference {x y : Word P} (e : syndrome A x = syndrome A y) :
    twist x y ∈ code A := by
  apply mem_code.mpr
  funext j
  simp only [syndrome,twist,xor_eq,sum_sub_distrib,Pi.zero_apply]
  exact sub_eq_zero.mpr (congrFun e j)

theorem code_add (A : Graph P Q) : AdditiveSet (code A) :=
  fun _ hx _ hy => difference ((mem_code.mp hx).trans (mem_code.mp hy).symm)

theorem code_size (A : Graph P Q) :
    2^Fintype.card P ≤ 2^Fintype.card Q * (code A).card := by
  let f := syndrome A
  let frame := fun y => univ.filter (fun z => f z = y)
  have each (y) : (frame y).card ≤ (code A).card := by
    rcases (frame y).eq_empty_or_nonempty with e | ⟨w,hw⟩
    · simp [e]
    apply card_le_card_of_injOn (twist w)
    · exact fun x hx => difference ((mem_filter.mp hw).2.trans (mem_filter.mp hx).2.symm)
    · intro x _ z _ e
      funext i
      have b := congrFun e i
      simp [twist] at b
      exact b
  have all : (univ : Finset (Word P)) ⊆ univ.biUnion frame :=
    fun x _ => mem_biUnion.mpr ⟨f x,mem_univ _,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have b := (card_le_card all).trans (card_biUnion_le.trans
    (sum_le_sum (fun y _ => each y)))
  simpa [Word,ZMod.card] using b

theorem distance (A : Graph P Q) {t : ℕ} (a : Sparse A) (b : Expands A t)
    {z : Word P} (hz : z ∈ code A)
    (n : (univ.filter (fun i => z i = true)).card ≤ t) : z = fun _ => false := by
  let s := univ.filter (fun i => z i = true)
  have c : Closed A ∅ s := by
    intro i hi h ih _
    by_contra! no
    have m : i ∈ rows A h := mem_filter.mpr ⟨mem_univ _,ih⟩
    have e : (∑ j ∈ rows A h, digit (z j)) = 0 := congrFun (mem_code.mp hz) h
    rw [sum_eq_single_of_mem i m] at e
    · simp [digit,(mem_filter.mp hi).2] at e
    · intro j hj ne
      have f : z j ≠ true := fun y => no j (mem_filter.mpr ⟨mem_univ _,y⟩) ne (mem_filter.mp hj).2
      simp [digit,f]
  have small := boundary a b n c
  rw [card_empty] at small
  have emp : s = ∅ := card_eq_zero.mp (by change 2*s.card ≤ 0 at small; omega)
  funext i
  cases h : z i with
  | false => rfl
  | true =>
    have u : i ∈ s := mem_filter.mpr ⟨mem_univ _,h⟩
    simp [emp] at u

end
end PlatosKey.Unique
