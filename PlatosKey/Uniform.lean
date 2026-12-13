module

public import PlatosKey.Stars
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

namespace PlatosKey
open Finset

/-! # The averaging argument in characteristics away from p -/

variable {I J R K : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  [CommRing R] [Field K]

/-- The group of all changes invisible to the pin and to every margin. -/
def circulation (R : Type) [CommRing R] (s : Stars I J) : AddSubgroup (Grid I J R) where
  carrier := {x | Seen s x 0 ∧ (∀ i, row x i = 0) ∧ (∀ j, col x j = 0)}
  zero_mem' := by simp [Seen, row, col]
  add_mem' := by
    rintro x y ⟨hx, rx, cx⟩ ⟨hy, ry, cy⟩
    refine ⟨fun i j hij => ?_, by simp [rx, ry], by simp [cx, cy]⟩
    simp [hx i j hij, hy i j hij]
  neg_mem' := by
    rintro x ⟨hx, rx, cx⟩
    refine ⟨fun i j hij => ?_, ?_, ?_⟩
    · simp [hx i j hij]
    · simpa [row] using rx
    · simpa [col] using cx

private def around [Fintype R] (s : Stars I J) (y : Grid I J R)
    [Fintype (circulation R s)] (nonzero : (Fintype.card (circulation R s) : K) ≠ 0) :
    Mean (Grid I J R) K where
  eval f := (∑ h : circulation R s, f (y + h.val)) / (Fintype.card (circulation R s) : K)
  add _ _ := by rw [sum_add_distrib, add_div]
  const c := by
    simp only [sum_const, card_univ, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ nonzero]

private theorem nonzeroCard {p : ℕ} [NeZero p] (s : Stars I J)
    [Fintype (circulation (ZMod (p^2)) s)] (h : (p : K) ≠ 0) :
    (Fintype.card (circulation (ZMod (p^2)) s) : K) ≠ 0 := by
  have hd := (circulation (ZMod (p^2)) s).card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd
  obtain ⟨k, hk⟩ := hd
  have hn : (Fintype.card (Grid I J (ZMod (p^2))) : K) ≠ 0 := by
    simp [Grid, ZMod.card, h]
  rw [hk, Nat.cast_mul] at hn
  exact fun he => hn (by simp [he])

/-- Each query hides the entire surplus in one unseen row. Moving it to
another unseen row amounts to shifting two entries in an unseen column. -/
theorem uniformAtlas {p d : ℕ} [NeZero p] (s : Stars I J) (x : Grid I J (ZMod (p^2)))
    (hx : Good s x) (hi : s.card + d < Fintype.card I)
    (hj : s.card + d < Fintype.card J) (hp : (p : K) ≠ 0) :
    Nonempty (Atlas K d s x) := by
  classical
  let R := ZMod (p^2)
  let Δ : R := (Fintype.card J : R) - Fintype.card I
  have data (u : Stars I J) (hu : u.card ≤ d) :
      ∃ a : I, Sum.inl a ∉ s ∪ u ∧ ∃ y : Grid I J R, Seen s y x ∧
        (∀ i, row y i = 1 + dotAt a Δ i) ∧ (∀ j, col y j = 1) := by
    have hs := card_union_le s u
    obtain ⟨a, ha⟩ := outsideRow (s ∪ u) (by omega)
    obtain ⟨b, hb⟩ := outsideCol (s ∪ u) (by omega)
    have ha' := fun h => ha (mem_union_left _ h)
    have hb' := fun h => hb (mem_union_left _ h)
    refine ⟨a, ha, ?_⟩
    obtain ⟨y, ey, ry, cy⟩ := prescribe s x a b ha' hb'
      (fun i => 1 + dotAt a Δ i) (fun _ => 1)
      (by simp [sum_add_distrib, dotAt, Δ, R])
      (fun i h => by
        have : i ≠ a := by rintro rfl; contradiction
        simp [hx.1 i h, dotAt, this])
      hx.2
    exact ⟨y, ey, fun i => congrFun ry i, fun j => congrFun cy j⟩
  let Q := {u : Stars I J // u.card ≤ d}
  choose a ha y hy ry cy using fun u : Q => data u.val u.property
  let z (u : Stars I J) : Grid I J R := if h : u.card ≤ d then y ⟨u,h⟩ else x
  have nz := nonzeroCard s hp
  refine ⟨⟨fun u => around s (z u) nz, ?_, ?_⟩⟩
  · intro u hu t ht f hf
    let U : Q := ⟨u,hu⟩
    have htd := (card_le_card ht).trans hu
    let T : Q := ⟨t,htd⟩
    have hs := card_union_le s u
    obtain ⟨b, hb⟩ := outsideCol (s ∪ u) (by omega)
    let l := spike (a U) b Δ - spike (a T) b Δ
    have hl : Seen (s ∪ t) l 0 := by
      intro i j h
      rcases h with h|h
      · have hU : i ≠ a U := by
          rintro rfl
          exact ha U (union_subset_union_right ht h)
        have hT : i ≠ a T := by rintro rfl; exact ha T h
        simp [l, spike, dotAt, hU, hT]
      · have : j ≠ b := by
          rintro rfl
          exact hb (union_subset_union_right ht h)
        simp [l, spike, dotAt, this]
    have mem : y U - y T - l ∈ circulation R s := by
      refine ⟨fun i j h => ?_, fun i => ?_, fun j => ?_⟩
      · simp [hy U i j h, hy T i j h, (hl.mono subset_union_left) i j h]
      · simp [l, ry]
      · simp [l, cy]
    let g : circulation R s := ⟨_, mem⟩
    simp only [around, z, dite_eq_left hu, dite_eq_left htd]
    congr 1
    refine Fintype.sum_equiv (Equiv.addLeft g) _ _ (fun w => ?_)
    apply hf
    intro i j h
    change (y U + w.val) i j = (y T + ((y U - y T - l) + w.val)) i j
    simp only [Pi.add_apply, Pi.sub_apply, (hl.mono subset_union_right) i j h, Pi.zero_apply]
    ring
  · intro u hu f c h
    let U : Q := ⟨u,hu⟩
    have key (w : circulation R s) : f (y U + w.val) = c := by
      apply h
      · intro i j hij
        simp [w.property.1 i j hij, hy U i j hij]
      · constructor
        · intro i h
          have : i ≠ a U := by rintro rfl; exact ha U (mem_union_right _ h)
          simp [ry, w.property.2.1, dotAt, this]
        · intro j h
          simp [cy, w.property.2.2]
    change (∑ w : circulation R s, f (z u + w.val)) / _ = c
    have hz : z u = y U := dite_eq_left hu
    rw [hz]
    simp only [key, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_comm, mul_div_cancel_right₀ _ nz]

end PlatosKey
