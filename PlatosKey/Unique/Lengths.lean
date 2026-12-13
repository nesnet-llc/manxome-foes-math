module

public import PlatosKey.Unique.Family

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Keep a prefix of the selected positions. Each accepted prefix has at
most two to the number of discarded positions many completions. -/
variable {P Q V I J K : Type} [Fintype P] [Fintype Q] [Fintype I] [Field K]

def liftRows (Q : Type) (B : Word P → J → I → K) (x : Word (P ⊕ Q)) := B (x ∘ Sum.inl)

-- Use the same function-space enumeration as in the general statement of Hard.
local instance (priority := 3000) {X Y : Type} : DecidableEq (X ⊕ Y) :=
  fun _ _ => Classical.propDecidable _

theorem completions (Q : Type) [Fintype Q] (B : Word P → J → I → K) :
    (univ.filter (Accepts (liftRows Q B))).card ≤
      (univ.filter (Accepts B)).card * 2^Fintype.card Q := by
  let f (x : Word (P ⊕ Q)) : Word P × Word Q := (x ∘ Sum.inl, x ∘ Sum.inr)
  have h : (univ.filter (Accepts (liftRows Q B))).card ≤
      ((univ.filter (Accepts B)) ×ˢ (univ : Finset (Word Q))).card := by
    apply card_le_card_of_injOn f
    · exact fun x hx => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩,
        mem_univ _⟩
    · intro x _ y _ eq
      funext i
      cases i with
      | inl i => exact congrFun (congrArg Prod.fst eq) i
      | inr i => exact congrFun (congrArg Prod.snd eq) i
  simpa [Word] using h

theorem all_lengths (n : ℕ) (big : 3*2^128 ≤ n) (P : Type) [Fintype P]
    (hp : Fintype.card P = n) :
    ∃ (V : Type) (_ : Fintype V) (Φ : Finset (Clause V)) (sel : P → V),
      Function.Injective sel ∧ n ≤ Fintype.card V ∧ Fintype.card V + Φ.card ≤ 2^53*n ∧
      (∀ w, Model Φ w ↔ w = fun _ => false) ∧
      ∀ d ≤ n / 2^128, ∀ (K I J : Type) [Field K] [Fintype I]
        (B : Word P → J → I → K) (f : I → Word V → K),
        Signal Φ sel (fun _ => false) d B f →
          2^(n/3) < (univ.filter (Accepts B)).card := by
  let k := n / 2^128 + 1
  let q := lengthAt k - n
  have h : n + q = lengthAt k ∧ q ≤ 2^128 := by unfold q lengthAt k; omega
  let X := P ⊕ Fin q
  have sz : Fintype.card X = n + q := by simp [X,hp]
  obtain ⟨V,fin,Φ,t,inj,lo,hi,u,a⟩ := family k (Nat.succ_pos _) X (sz.trans h.1)
  refine ⟨V,fin,Φ,t ∘ Sum.inl,inj.comp Sum.inl_injective,by omega,by omega,u,?_⟩
  intro d hd K I J fld fi B f cert
  have b := a d (by unfold k; omega) K I J (liftRows (Fin q) B) f cert
  have c := b.trans_le (completions (Fin q) B)
  rw [sz,Fintype.card_fin] at c
  by_contra! e
  have bad := c.trans_le (Nat.mul_le_mul_right _ e)
  rw [← pow_add] at bad
  exact (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show n/3 + q ≤ (n+q)/2 by omega)).not_gt bad

end
end PlatosKey.Unique
