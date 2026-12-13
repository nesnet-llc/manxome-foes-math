module

public import PlatosKey.Integer.Join
public import PlatosKey.Integer.Algebra

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # Two short identities just one Boolean split away

The same example that defeats all individual constant-output certificates
admits low-degree identities with conflicting Boolean conclusions.
-/

variable {X V R : Type} [Fintype V] [CommRing R] {A : Finset (Clause X)}
    {Φ : Finset (Clause V)} {b : Bool}

def flag (R : Type) [CommRing R] (b x : Bool) : R := if x = b then 1 else 0

namespace Port

variable (P : Port A V)

/-- Split the indicator of an active old failure according to the helper.
Both multipliers are literal products on exactly two coordinates. -/
theorem piece (sub : P.guarded b ⊆ Φ) (c : A) :
    Span Φ 2 (fun w => flag R b (w P.sel) * failVal R c.val (w ∘ P.raw)) := by
  have gateMem : P.gate b c ∈ Φ := sub (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
  have bodyMem : P.body c ∈ Φ := sub (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
  have h1 := Span.literal (R := R) gateMem (P.tail_card c).le (P.paint c)
  have hk : P.key c ≠ P.sel := P.sep _
  have n : ( {P.sel, P.key c} : Finset V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have h2 := Span.literal (R := R) bodyMem n (P.gate b c).pattern
  have e : (fun w => flag R b (w P.sel) * failVal R c.val (w ∘ P.raw)) =
      (fun w => pattern R (P.tail c) (P.paint c) w * failVal R (P.gate b c) w +
        pattern R {P.sel,P.key c} (P.gate b c).pattern w * failVal R (P.body c) w) := by
    funext w
    have pair : Agree id {P.sel,P.key c} w (P.gate b c).pattern ↔
        w P.sel = b ∧ P.bad c w := by
      simp [Agree, gate, hk, bad]
    simp only [flag, failVal, pattern, P.gate_iff, P.body_iff, P.split_iff, pair]
    cases he : w (P.aux c) <;>
      by_cases hs : w P.sel = b <;> by_cases hb : P.bad c w <;>
      by_cases ht : Agree id (P.tail c) w (P.paint c) <;> simp [hs, hb, ht]
  rw [e]
  exact h1.add h2

theorem expose (sub : P.guarded b ⊆ Φ) (cert : Weighted A (fun _ => (1 : R))) :
    Span Φ 2 (fun w => flag R b (w P.sel)) := by
  obtain ⟨a,ha⟩ := cert
  let f := fun (c : A) (w : Word V) =>
    a c.val * (flag R b (w P.sel) * failVal R c.val (w ∘ P.raw))
  have h : Span Φ 2 (fun w => ∑ c : A, f c w) :=
    Span.sum _ f (fun c _ => Span.scale _ (P.piece sub c))
  have eq : (fun w => ∑ c : A, f c w) = (fun w => flag R b (w P.sel)) := by
    funext w
    have e : (∑ c : A, a c.val * failVal R c.val (w ∘ P.raw)) = 1 := by
      change (∑ c ∈ A.attach, a c.val * failVal R c.val (w ∘ P.raw)) = 1
      rw [sum_attach A (fun c => a c * failVal R c (w ∘ P.raw))]
      exact ha _
    calc
      _ = flag R b (w P.sel) * ∑ c : A, a c.val * failVal R c.val (w ∘ P.raw) := by
        rw [mul_sum]
        exact sum_congr rfl (fun c _ => by unfold f; ring)
      _ = _ := by rw [e,mul_one]
  exact eq ▸ h

end Port

/-- A proof of each selector indicator, with different arithmetic
on the two sides. The output need not be a constant. -/
def Split (Φ : Finset (Clause V)) (v : V) : Prop :=
  Span Φ 2 (fun w => flag (ZMod 2) false (w v)) ∧
  Span Φ 2 (fun w => flag (ZMod 3) true (w v))

theorem join_split {Y : Type} [Fintype X] [Fintype Y] {D : Finset (Clause Y)}
    (a : Weighted A (fun _ => (1 : ZMod 2))) (e : Weighted D (fun _ => (1 : ZMod 3))) :
    Split (join A D) none :=
  ⟨(left A D).expose subset_union_left a, (right A D).expose subset_union_right e⟩

variable {v : V} {d : ℕ} {y : Table V ℤ}

theorem Split.unsat (h : Split Φ v) : ¬Satisfiable Φ := by
  rintro ⟨w,hw⟩
  have zero {K : Type} [CommRing K] {f : Word V → K} (hf : Span Φ 2 f) : f w = 0 := by
    obtain ⟨a,_,eq⟩ := hf
    rw [← eq, combine_word]
    exact sum_eq_zero (fun c hc => by simp [failVal, hw c hc])
  cases e : w v with
  | false => simpa [flag,e] using zero h.1
  | true => simpa [flag,e] using zero h.2

/-- The selector moment of any integral point is 1 modulo 2 and 0 modulo 3. -/
theorem Split.residues (h : Split Φ v) (p : Point Φ d y) (hd : 2 ≤ d) :
    ((y {v} : ℤ) : ZMod 2) = 1 ∧ ((y {v} : ℤ) : ZMod 3) = 0 := by
  obtain ⟨a,ha,ea⟩ := h.1.mono hd
  obtain ⟨b,hb,eb⟩ := h.2.mono hd
  have e2 := extend (Φ := Φ) (b := 1) a {v} (-1) (fun w => by
    rw [ea]
    cases e : w v <;> simp [flag,mon,e]
    decide)
  have e3 := extend (Φ := Φ) (b := 0) b {v} 1 (fun w => by
    rw [eb]
    cases e : w v <;> simp [flag,mon,e])
  have x := e2 (fun s => (y s : ZMod 2))
  have z := e3 (fun s => (y s : ZMod 3))
  rw [p.vanish _ ha, p.1, Int.cast_one, mul_one, neg_one_mul, ← sub_eq_add_neg] at x
  rw [p.vanish _ hb, zero_mul, zero_add, one_mul] at z
  exact ⟨(sub_eq_zero.mp x.symm).symm,z.symm⟩

theorem Split.nonBoolean (h : Split Φ v) (p : Point Φ d y) (hd : 2 ≤ d) :
    y {v} ≠ 0 ∧ y {v} ≠ 1 := by
  obtain ⟨x,z⟩ := h.residues p hd
  exact ⟨fun e => by simp [e] at x, fun e => by simp [e] at z⟩

end
end PlatosKey.Integer
