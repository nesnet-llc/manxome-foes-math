module

public import PlatosKey.Unique.Net

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

namespace Net
variable {P Q H : Type} [Fintype P] [Fintype Q] [Fintype H]
  (A : Graph P Q) (G : Graph P H)

omit [Fintype H] [Fintype Q] in
theorem plant : Tests A G (fun _ => false) := by
  simp [Tests,anyBit,oddBit,digit,show unpack 0 = false by decide]

theorem only (a : Sparse A) (b : Expands A (Fintype.card H))
    (w : Word (V A G)) (test : Tests A G w) : w = fun _ => false := by
  obtain ⟨⟨o,e⟩,⟨p,l⟩,c⟩ := test
  have good : raw A G w ∈ code A := by
    apply mem_code.mpr
    funext q
    have y := l q
    rw [p,total] at y
    simpa only [digit_unpack,show digit false = 0 by rfl,Pi.zero_apply] using congrArg digit y
  let s := univ.filter (fun i => raw A G w i = true)
  have eq (i) : raw A G w i = true ↔ ∃ j, w (edge A G i j) = true := by
    change w (bit A G i) = true ↔ _
    rw [← e,o]
    simp [anyBit]
  have pick (i : ↥s) : ∃ h, ∃ u : h ∈ G i.val, w (edge A G i.val ⟨h,u⟩) = true := by
    obtain ⟨j,hj⟩ := (eq i.val).mp (mem_filter.mp i.property).2
    exact ⟨j.val,j.property,hj⟩
  choose f hf ef using pick
  have sel (i : ↥s) (h) (u : f i = h) :
      ∃ v : ↥(rows G h), v.val = i.val ∧ w (fromHole A G h v) = true := by
    subst h
    exact ⟨⟨i.val,mem_filter.mpr ⟨mem_univ _,hf i⟩⟩,rfl,ef i⟩
  have inj : Function.Injective f := by
    intro i j h
    obtain ⟨v,r,t⟩ := sel i _ h
    obtain ⟨u,m,n⟩ := sel j _ rfl
    exact Subtype.ext (r.symm.trans ((c _ v u t n).trans m))
  have small : s.card ≤ Fintype.card H := by simpa using Fintype.card_le_of_injective f inj
  have zero := distance A a b good small
  have z (i) : w (bit A G i) = false := congrFun zero i
  have no (i j) : w (edge A G i j) = false := by
    have h := (eq i).mpr
    rw [zero] at h
    exact Bool.eq_false_iff.mpr fun t => Bool.false_ne_true (h ⟨j,t⟩)
  funext v
  rcases v with i | ⟨i,h⟩ | ⟨i,s⟩ | ⟨q,s⟩
  · exact z i
  · exact no i h
  · change w (out A G i s) = false
    simp [o,anyBit,no]
  · change w (par A G q s) = false
    simp [p,oddBit,checkIn,z,digit,show unpack 0 = false by decide]

end Net

end
end PlatosKey.Unique
