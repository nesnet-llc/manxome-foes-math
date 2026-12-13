module

public import PlatosKey.Integer.Identities
public import PlatosKey.Uniform

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # Unnormalized counts with an invisible exceptional row

No division or field is needed. The same cardinal multiplies all
marginals. Its divisibility, rather than its exact value, will suffice.
-/

variable {V I J R : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing R]

def defect (R : Type) [CommRing R] (I J : Type) [Fintype I] [Fintype J] : R :=
  (Fintype.card J : R) - Fintype.card I

def Except (a : I) (x : Grid I J R) : Prop :=
  (∀ i, row x i = 1 + dotAt a (defect R I J) i) ∧ (∀ j, col x j = 1)

omit [DecidableEq J] in
lemma Except.good {a : I} {x : Grid I J R} (h : Except a x)
    {t : Stars I J} (ha : Sum.inl a ∉ t) : Good t x := by
  refine ⟨fun i hi => ?_, fun j _ => h.2 j⟩
  have hi' : i ≠ a := by rintro rfl; contradiction
  simp [h.1, dotAt, hi']

abbrev H (I J R : Type) [Fintype I] [Fintype J] [CommRing R] :=
  circulation (I := I) (J := J) R ∅

omit [DecidableEq J] in
lemma Except.shift {a : I} {x : Grid I J R} (h : Except a x) (z : H I J R) :
    Except a (x + z.val) := by
  exact ⟨fun i => by simp [h.1, z.property.2.1], fun j => by simp [h.2, z.property.2.2]⟩

lemma fill (a : I) (b : J) : ∃ x : Grid I J R, Except a x := by
  obtain ⟨x, _, r, c⟩ := prescribe (∅ : Stars I J) (0 : Grid I J R) a b
    (by simp) (by simp) (fun i => 1 + dotAt a (defect R I J) i) (fun _ => 1)
    (by simp [sum_add_distrib, dotAt, defect]) (by simp) (by simp)
  exact ⟨x, fun i => congrFun r i, fun j => congrFun c j⟩

/-- The unnormalized sum is independent of the hidden row and base grid.
The translation changes no entry visible on the tested stars. -/
lemma move [Fintype (H I J R)] {x y : Grid I J R} {a a' : I} {t : Stars I J}
    (hx : Except a x) (hy : Except a' y) (ha : Sum.inl a ∉ t) (ha' : Sum.inl a' ∉ t)
    (b : J) (hb : Sum.inr b ∉ t) (f : Grid I J R → ℤ) (hf : Looks t f) :
    ∑ z : H I J R, f (x + z.val) = ∑ z : H I J R, f (y + z.val) := by
  let l := spike a b (defect R I J) - spike a' b (defect R I J)
  have invisible : Seen t l 0 := by
    intro i j h
    rcases h with h|h
    · have h1 : i ≠ a := by rintro rfl; contradiction
      have h2 : i ≠ a' := by rintro rfl; contradiction
      simp [l, spike, dotAt, h1, h2]
    · have h1 : j ≠ b := by rintro rfl; contradiction
      simp [l, spike, dotAt, h1]
  have mem : x - y - l ∈ H I J R := by
    refine ⟨by simp [Seen], fun i => ?_, fun j => ?_⟩
    · simp [l, hx.1, hy.1]
    · simp [l, hx.2, hy.2]
  let g : H I J R := ⟨_,mem⟩
  refine Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun z => ?_)
  apply hf
  intro i j h
  change (x + z.val) i j = (y + ((x - y - l) + z.val)) i j
  simp only [Pi.add_apply, Pi.sub_apply, invisible i j h, Pi.zero_apply]
  ring

def Mass (Φ : Finset (Clause V)) (d B : ℕ) (y : Table V ℤ) : Prop :=
  y ∅ = (B : ℤ) ∧ ∀ c ∈ Φ, ∀ s : Finset V, s.card ≤ d → momentRow c s y = 0

variable {Φ : Finset (Clause V)} {d : ℕ}

theorem counts [Fintype (H I J R)] (E : Encoding I J R V Φ)
    (hi : d + 4 < Fintype.card I) (hj : d + 4 < Fintype.card J) :
    ∃ y, Mass Φ d (Fintype.card (H I J R)) y := by
  let view := fun (s : Finset V) => s.image E.owner
  let Q := {s : Finset V // s.card ≤ d + 3}
  have data (s : Q) :
      ∃ a : I, Sum.inl a ∉ view s.val ∧ ∃ x : Grid I J R, Except a x := by
    have hs : (view s.val).card ≤ d + 3 := card_image_le.trans s.property
    obtain ⟨a, ha⟩ := outsideRow (view s.val) (by omega)
    obtain ⟨b, _⟩ := outsideCol (view s.val) (by omega)
    exact ⟨a,ha,fill a b⟩
  choose a ha x hx using data
  let y : Table V ℤ := fun s => if hs : s.card ≤ d + 3 then
      ∑ z : H I J R, mon ℤ (E.decode (x ⟨s,hs⟩ + z.val)) s else 0
  refine ⟨y, by simp [y], ?_⟩
  intro c hc s hs
  obtain ⟨j, hjc⟩ := E.legal c hc
  let u := s ∪ c.vars
  have hu : u.card ≤ d + 3 := (card_union_le _ _).trans (by rw [c.three]; omega)
  let t := insert j (view u)
  have ht : t.card ≤ d + 4 := (card_insert_le _ _).trans
    (Nat.succ_le_succ (card_image_le.trans hu))
  obtain ⟨i, ho⟩ := outsideRow t (by omega)
  obtain ⟨b, hb⟩ := outsideCol t (by omega)
  obtain ⟨w, hw⟩ := fill (R := R) i b
  let D := fun z : H I J R => E.decode (w + z.val)
  let Y : Table V ℤ := fun r => ∑ z : H I J R, mon ℤ (D z) r
  have agree (r : Finset V) (hr : r ⊆ u) : y r = Y r := by
    have small := (card_le_card hr).trans hu
    have inc : view r ⊆ t := (image_mono E.owner hr).trans (subset_insert _ _)
    dsimp only [y]
    rw [dite_eq_left small]
    apply move (hx ⟨r,small⟩) hw (ha ⟨r,small⟩) (fun h => ho (inc h)) b
      (fun h => hb (inc h)) (fun g => mon ℤ (E.decode g) r)
    intro g g' h
    have eq : (∀ v ∈ r, E.decode g v = true) ↔ (∀ v ∈ r, E.decode g' v = true) := by
      have bits (v) (hv : v ∈ r) := E.reads _ _ _ h v (mem_image_of_mem E.owner hv)
      exact ⟨fun l v hv => (bits v hv).symm.trans (l v hv),
        fun l v hv => (bits v hv).trans (l v hv)⟩
    simp only [mon, eq]
  have eq : momentRow c s y = momentRow c s Y := by
    apply sum_congr rfl
    intro r hr
    rw [agree]
    exact union_subset_union (Subset.refl _) (union_subset (filter_subset _ _)
      ((mem_powerset.mp hr).trans (filter_subset _ _)))
  rw [eq]
  unfold Y
  rw [row_sum]
  apply sum_eq_zero
  intro z _
  have good : Good {j} (w + z.val) :=
    (hw.shift z).good (fun h => ho ((singleton_subset_iff.mpr (mem_insert_self _ _)) h))
  rw [row_word]
  simp [D, failVal, hjc _ good]

/-- No cardinality formula for the kernel is needed. -/
theorem mass_dvd (I J : Type) [Fintype I] [Fintype J] (p : ℕ) [NeZero p]
    [Fintype (H I J (ZMod p))] :
    Fintype.card (H I J (ZMod p)) ∣ (p^Fintype.card J)^Fintype.card I := by
  have h := (H I J (ZMod p)).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  simpa [Grid, ZMod.card] using h

end
end PlatosKey.Integer
