module

public import PlatosKey.Integer.Algebra

@[expose] public section

namespace PlatosKey.Integer
open Finset
open scoped Classical
noncomputable section

/-! # Exact change of coordinates to local signed integer tables

A context table is represented using full words. Only their restrictions
to the context matter. Our reverse construction sets the other bits to
false. There is no nonnegativity assumption.
-/

variable {V : Type} [Fintype V] {Φ : Finset (Clause V)} {d : ℕ}

def LocalTables (Φ : Finset (Clause V)) (k : ℕ) : Prop :=
  ∃ L : Finset V → Word V → ℤ,
    (∀ u, u.card ≤ k → ∑ w, L u w = 1) ∧
    (∀ u, u.card ≤ k → ∀ t ⊆ u, ∀ f : Word V → ℤ, Reads id t f →
      ∑ w, L u w * f w = ∑ w, L t w * f w) ∧
    (∀ u, u.card ≤ k → ∀ c ∈ Φ, c.vars ⊆ u → ∀ w, c.fails w → L u w = 0)

def moments (m : Word V → ℤ) : Table V ℤ :=
  fun s => ∑ w, m w * mon ℤ w s

lemma row_moments (m : Word V → ℤ) (c : Clause V) (s : Finset V) :
    momentRow c s (moments m) = ∑ w, m w * (mon ℤ w s * failVal ℤ c w) := by
  unfold moments
  rw [row_sum]
  apply sum_congr rfl
  intro w _
  rw [← row_word]
  simp only [momentRow, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem from_local (h : LocalTables Φ (d+3)) : ∃ y, Point Φ d y := by
  obtain ⟨L,norm,consistent,safe⟩ := h
  let y : Table V ℤ := fun s => moments (L s) s
  refine ⟨y, by simpa [y,moments] using norm ∅ (by simp), ?_⟩
  intro c hc s hs
  let u := s ∪ c.vars
  have hu : u.card ≤ d+3 := (card_union_le _ _).trans (by rw [c.three]; omega)
  have agree (t : Finset V) (ht : t ⊆ u) : y t = moments (L u) t := by
    symm
    apply consistent _ hu t ht (fun w => mon ℤ w t)
    intro v w he
    have iff : (∀ i ∈ t, v i = true) ↔ (∀ i ∈ t, w i = true) :=
      ⟨fun l i hi => (he i hi).symm.trans (l i hi),
       fun l i hi => (he i hi).trans (l i hi)⟩
    change mon ℤ v t = mon ℤ w t
    unfold mon
    split_ifs <;> grind
  have e : momentRow c s y = momentRow c s (moments (L u)) := by
    apply sum_congr rfl
    intro t ht
    rw [agree]
    exact union_subset_union (Subset.refl _) (union_subset (filter_subset _ _)
      ((mem_powerset.mp ht).trans (filter_subset _ _)))
  rw [e, row_moments]
  apply sum_eq_zero
  intro w _
  by_cases f : c.fails w
  · rw [safe u hu c hc subset_union_right w f, zero_mul]
  · simp [failVal,f]

lemma moments_sum {ι : Type} (s : Finset ι) (m : ι → Word V → ℤ) :
    moments (fun w => ∑ i ∈ s, m i w) = (fun r => ∑ i ∈ s, moments (m i) r) := by
  funext r
  simp only [moments, sum_mul]
  rw [sum_comm]

/-- Integral Möbius inversion by triangular induction. -/
theorem represent (y : Table V ℤ) : ∃ m : Word V → ℤ, moments m = y := by
  have basic (s : Finset V) : ∃ m : Word V → ℤ, moments m = unit s := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      let S := s.powerset.erase s
      have small (t : S) : ∃ m : Word V → ℤ, moments m = unit t.val :=
        ih _ (Finset.ssubset_iff_subset_ne.mpr
          ⟨mem_powerset.mp (mem_erase.mp t.property).2,(mem_erase.mp t.property).1⟩)
      choose a ha using small
      let z : Word V := fun v => decide (v ∈ s)
      let m : Word V → ℤ := fun w => if w = z then 1 else 0
      let k : Word V → ℤ := fun w => ∑ i : S, a i w
      refine ⟨fun w => m w - k w, ?_⟩
      funext t
      have diff : moments (fun w => m w - k w) t = moments m t - moments k t := by
        simp [moments, sub_mul, sum_sub_distrib]
      have mz : moments m t = mon ℤ z t := by simp [m,moments,ite_mul]
      have ke : moments k t = ∑ i ∈ S, unit i t := by
        unfold k
        rw [moments_sum]
        simp only [ha]
        exact sum_attach S (fun i => unit i t)
      rw [diff, mz, ke, sub_eq_iff_eq_add]
      have eq := congrFun (unit_sum (R := ℤ) s) t
      exact eq.symm.trans (add_sum_erase _ (fun i => unit i t)
        (mem_powerset.mpr (Subset.refl s))).symm
  choose m hm using basic
  refine ⟨fun w => ∑ s : Finset V, y s * m s w, ?_⟩
  rw [moments_sum]
  have scaled (i : Finset V) (t : Finset V) :
      moments (fun w => y i * m i w) t = y i * unit i t := by
    rw [← hm]
    simp [moments, mul_sum, mul_assoc]
  funext t
  simp only [scaled]
  simp [unit]

theorem annihilate {m : Word V → ℤ} (p : Point Φ d (moments m))
    {f : Word V → ℤ} (hf : Span Φ d f) :
    ∑ w, m w * f w = 0 := by
  obtain ⟨a,ha,e⟩ := hf
  have z := p.vanish a ha
  simp only [Int.cast_id] at z
  rw [← z]
  simp only [← e, row_word, combine, row_moments, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  exact sum_congr rfl (fun _ _ => by ring)

/-- Project a signed measure onto a context and set unseen bits to false. -/
def project (m : Word V → ℤ) (u : Finset V) (b : Word V) : ℤ :=
  ∑ w, if mask id u w = b then m w else 0

lemma projection (m : Word V → ℤ) {u t : Finset V} (hu : t ⊆ u)
    (f : Word V → ℤ) (hf : Reads id t f) :
    ∑ b, project m u b * f b = ∑ w, m w * f w := by
  simp only [project, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_ite_eq, ite_eq_left (mem_univ _)]
  exact congrArg (m w * ·) (hf _ _ (fun i hi => by simp [mask,show i ∈ u from hu hi]))

lemma legal_projection {m : Word V → ℤ} (p : Point Φ d (moments m))
    (u : Finset V) (hu : u.card ≤ d+3) (c : Clause V) (hc : c ∈ Φ)
    (sub : c.vars ⊆ u) (b : Word V) (fail : c.fails b) :
    project m u b = 0 := by
  by_cases hit : ∃ x, mask id u x = b
  · obtain ⟨x,hx⟩ := hit
    let t := u \ c.vars
    have small : t.card ≤ d := by
      rw [show t = u \ c.vars from rfl,card_sdiff_of_subset sub,c.three]
      omega
    have e (w : Word V) :
        mask id u w = b ↔ Agree id t w b ∧ c.fails w := by
      constructor
      · intro eq
        have same (i) (hi : i ∈ u) : w i = b i := by
          simpa [mask,hi] using congrFun eq i
        exact ⟨fun i hi => same i (mem_sdiff.mp hi).1,
          fun i hi => (same i (sub hi)).trans (fail i hi)⟩
      · rintro ⟨ht,hc'⟩
        funext i
        by_cases hi : i ∈ u
        · have eq : w i = b i := by
            by_cases ci : i ∈ c.vars
            · exact (hc' i ci).trans (fail i ci).symm
            · exact ht i (mem_sdiff.mpr ⟨hi,ci⟩)
          simp [mask,hi,eq]
        · rw [← hx]
          simp [mask,hi]
    have z := annihilate p (Span.literal hc small b)
    refine Eq.trans ?_ z
    unfold project
    apply sum_congr rfl
    intro w _
    simp only [e w,pattern,failVal]
    split_ifs <;> simp_all
  · exact sum_eq_zero (fun w _ => ite_eq_right (fun h => hit ⟨w,h⟩))

theorem to_local {y : Table V ℤ} (p : Point Φ d y) : LocalTables Φ (d+3) := by
  obtain ⟨m,rfl⟩ := represent y
  refine ⟨project m, ?_, ?_, legal_projection p⟩
  · intro u _
    have eq := projection m (Subset.refl u) (fun _ => 1) (fun _ _ _ => rfl)
    have norm := p.1
    simp only [moments,mon_empty,mul_one] at norm
    simpa only [mul_one,norm] using eq
  · intro u _ t ht f hf
    exact (projection m ht f hf).trans (projection m (Subset.refl _) f hf).symm

/-- Exact offset for strict clauses of arity three. -/
theorem point_iff_local : (∃ y, Point Φ d y) ↔ LocalTables Φ (d+3) :=
  ⟨fun ⟨_,p⟩ => to_local p, from_local⟩

end
end PlatosKey.Integer
