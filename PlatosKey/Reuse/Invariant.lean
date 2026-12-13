module

public import PlatosKey.Reuse.System

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! The substitution may use a different list for each pigeon. To invalidate
a learning step it is enough to extend each local injection separately for
each known clause. These extensions need not satisfy the whole input. -/

variable {V P H R : Type} [CommRing R]

structure View (V P H : Type) where
  owner : V → P
  read : V → H → Bool

def View.word (e : View V P H) (x : P → H) : Word V := fun v => e.read v (x (e.owner v))

omit [CommRing R] in
theorem View.local (e : View V P H) {t : Finset V} {f : Word V → R} (h : On t f) :
    On (t.image e.owner) (f ∘ e.word) := by
  intro x y eq
  exact h _ _ fun v hv => congrArg (e.read v) (eq _ (mem_image_of_mem e.owner hv))

theorem View.low (e : View V P H) {d : ℕ} {f : Word V → R} (h : Low d f) :
    Low d (f ∘ e.word) := by
  unfold Low at *
  induction h with
  | zero => exact .zero
  | one ht n => exact .one (e.local ht) (card_image_le.trans n)
  | plus _ _ a b => exact a.plus b

variable {Φ : Finset (Clause V)} {B : Finset (Block V)} {c : Block V}
  {L : P → Finset H} {d : ℕ} {e : View V P H}

def Test (e : View V P H) (L : P → Finset H) (Φ : Finset (Clause V))
    (B : Finset (Block V)) (c : Block V) (d : ℕ) :=
  ∀ b, Known Φ B b → ∀ t : Finset P, t.card ≤ d → ∀ x, Legal L t x →
    ∃ w, c.hit w ∧ ¬b.hit w ∧ ∀ v, e.owner v ∈ t → e.word x v = w v

theorem Bad.map {S : Type} [CommRing S] {f : (P → H) → R} (h : Bad L d f)
    (a : R → S) (z : a 0 = 0) (add : ∀ u v, a (u+v) = a u + a v) :
    Bad L d (a ∘ f) := by
  unfold Bad at *
  induction h with
  | zero =>
    rw [show a ∘ (0 : (P → H) → R) = 0 by ext; simp [z]]
    exact .zero
  | one hf ht =>
    exact .one (fun x y e => congrArg a (hf x y e)) ⟨ht.1,fun x hx => by simp [ht.2 x hx,z]⟩
  | @plus g h _ _ ih jh =>
    rw [show a ∘ (g+h) = a ∘ g + a ∘ h by ext; simp [add]]
    exact ih.plus jh

theorem invariant [Fintype P] [Nonempty H] (big : ∀ i, budget (d+d) ≤ (L i).card)
    (test : Test e L Φ B c d) {f : Word V → R} (h : Derive Φ B c d f) :
    Bad L d (f ∘ e.word) := by
  induction h with
  | @seed _ _ t f b kn n loc imp =>
    refine .one (e.local loc) ⟨card_image_le.trans n,?_⟩
    intro x hx
    obtain ⟨w,cw,bw,ag⟩ := test _ kn _ (card_image_le.trans n) x hx
    rw [Function.comp_apply, loc _ w (fun i hi => ag i (mem_image_of_mem _ hi))]
    exact Classical.byContradiction fun ne => bw (imp w cw ne)
  | add _ _ ih jh => exact Pieces.plus ih jh
  | mul _ a b ih => exact (ih.product (e.low a)).shrink big (e.low b)
  | change _ n a b imp ih =>
    have sz (i) : budget d ≤ (L i).card :=
      (Nat.mul_le_mul (Nat.le_add_right d d) (Nat.succ_le_succ (Nat.le_add_right d d))).trans (big i)
    refine .one (e.local b) ⟨card_image_le.trans n,fun x hx => ?_⟩
    exact imp _ (ih.localize sz (e.local a) x hx)
  | linear a z add _ ih => exact ih.map a z add

theorem no_learn [Fintype P] [Nonempty H] (big : ∀ i, budget (d+d) ≤ (L i).card)
    (test : Test e L Φ B c d) (h : Learn Φ d B c) : False := by
  obtain ⟨T,inst,r,nr,proof⟩ := h
  have sz (i) : budget d ≤ (L i).card :=
    (Nat.mul_le_mul (Nat.le_add_right d d) (Nat.succ_le_succ (Nat.le_add_right d d))).trans (big i)
  exact nr ((invariant big test proof).localize sz (s := ∅) (fun _ _ _ => rfl)
    (fun _ => Classical.arbitrary H) (by simp [Legal]))

end
end PlatosKey.Reuse
