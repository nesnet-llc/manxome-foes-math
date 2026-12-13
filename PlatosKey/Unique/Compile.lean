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

def cost (n q h L : ℕ) := n*2^6 + n + (q*2^48 + q + h*(L*L))

set_option maxHeartbeats 900000 in
theorem compile {L : ℕ} (big : 3 ≤ Fintype.card (V A G)) (a : Thin A 48)
    (b : Sparse G) (c : Thin G L) :
    Bank G (code A) (view A G) (Tests A G)
      (cost (Fintype.card P) (Fintype.card Q) (Fintype.card H) L) := by
  have ors : Bank G (code A) (view A G)
      (fun w => ∀ i s, w (out A G i s) = anyBit (w ∘ edge A G i) s)
      (Fintype.card P*2^6) := by
    refine Bank.all (fun i w => ∀ s, w (out A G i s) = anyBit (w ∘ edge A G i) s) ?_
    intro i
    refine (gates big (edge A G i) (out A G i) (fun w => anyBit (w ∘ edge A G i))
      false (· || ·) (by simp [anyBit]) (fun w => any_step _) (fun _ _ _ _ => rfl)).up ?_
    exact Nat.pow_le_pow_right (by decide) (by simpa using b i)
  have ends : Bank G (code A) (view A G)
      (fun w => ∀ i, w (out A G i univ) = w (bit A G i)) (Fintype.card P*1) := by
    refine Bank.all (fun i w => w (out A G i univ) = w (bit A G i)) ?_
    intro i
    let u := out A G i univ
    let v := bit A G i
    refine tiny big _ (triple u v v) ?_ ?_
    · intro x y h
      exact congrArg₂ Eq (h u (by simp)) (h v (by simp))
    · intro z _; refine ⟨{i},by simp,fun x hx => ?_⟩
      obtain ⟨h,ih,hit⟩ := hx i (mem_singleton_self _)
      change anyBit (active G z x i) univ = z i
      apply Bool.eq_iff_iff.mpr
      simp only [anyBit,decide_eq_true_eq,mem_univ,true_and,active,Bool.and_eq_true]
      exact ⟨fun ⟨_,e,_⟩ => e,fun e => ⟨⟨h,ih⟩,e,hit⟩⟩
  have pars : Bank G (code A) (view A G)
      (fun w => ∀ q s, w (par A G q s) = oddBit (w ∘ checkIn A G q) s)
      (Fintype.card Q*2^48) := by
    refine Bank.all (fun q w => ∀ s, w (par A G q s) = oddBit (w ∘ checkIn A G q) s) ?_
    intro q
    refine (gates big (checkIn A G q) (par A G q) (fun w => oddBit (w ∘ checkIn A G q))
      false (fun u v => unpack (digit u + digit v))
      (by simp [oddBit,show unpack 0 = false by decide]) (fun w => odd_step _)
      (fun _ _ _ _ => rfl)).up ?_
    exact Nat.pow_le_pow_right (by decide) (by simpa using a q)
  have checks : Bank G (code A) (view A G)
      (fun w => ∀ q, w (par A G q univ) = false) (Fintype.card Q*1) := by
    refine Bank.all (fun q w => w (par A G q univ) = false) ?_
    intro q
    refine atom big {par A G q univ} (by simp)
      (fun x y h => congrArg (· = false) (h _ (mem_singleton_self _))) ?_
    intro z hz x
    change oddBit (view A G z x ∘ checkIn A G q) univ = false
    rw [total,read,mem_code.mp hz]
    exact show unpack 0 = false by decide
  rw [mul_one] at ends checks
  refine (ors.and ends).and ((pars.and checks).and ?_)
  refine Bank.all (fun h w => ∀ i j, w (fromHole A G h i) = true →
    w (fromHole A G h j) = true → i.val = j.val) ?_
  intro h
  let t := fromHole A G h
  let p := fun (i j : ↥(rows G h)) (w : Word (V A G)) =>
    w (t i) = true → w (t j) = true → i.val = j.val
  have pair (i j) : Bank G (code A) (view A G) (p i j) 1 := by
    refine atom big _ (triple (t i) (t j) (t j)) ?_ ?_
    · intro x y e
      dsimp [p]
      rw [e (t i) (by simp),e (t j) (by simp)]
    · intro z _ x
      simp only [p,t,fromHole,edge,view,active,Bool.and_eq_true,decide_eq_true_eq]
      grind
  refine (Bank.all (fun i w => ∀ j, p i j w) (fun i => Bank.all (p i) (pair i))).up ?_
  simpa using Nat.mul_le_mul (c h) (c h)

end Net

end
end PlatosKey.Unique
