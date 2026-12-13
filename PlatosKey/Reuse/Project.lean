module

public import PlatosKey.Reuse.Restore

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Project a sum of local obstructions to a smaller collection of scopes.
The terms can cancel across unrelated supports. -/

variable {P H R : Type} [CommRing R] {s : Finset P} {L : P → Finset H}
  {f g : (P → H) → R} {d : ℕ}

def Built (L : P → Finset H) (A : Finset P → Prop) (f : (P → H) → R) :=
  Pieces (fun t g => A t ∧ Null L t g) f

theorem gather {A : Finset P → Prop} (h : Built L A f) (s : Finset P) :
    ∃ g u, On s g ∧ Null L s g ∧ Built L (fun t => A t ∧ t ≠ s) u ∧ f = g + u := by
  unfold Built at h
  induction h with
  | zero => exact ⟨0,0,fun _ _ _ => rfl,fun _ _ => rfl,.zero,by simp⟩
  | @one t g hg ht =>
    by_cases eq : t = s
    · subst t
      exact ⟨g,0,hg,ht.2,.zero,by simp⟩
    · exact ⟨0,g,fun _ _ _ => rfl,fun _ _ => rfl,.one hg ⟨⟨ht.1,eq⟩,ht.2⟩,by simp⟩
  | plus _ _ ih jh =>
    obtain ⟨g,u,og,ng,bu,rfl⟩ := ih
    obtain ⟨k,v,ok,nk,bv,rfl⟩ := jh
    exact ⟨g+k,u+v,og.add ok,ng.add nk,Pieces.plus bu bv,by rw [add_add_add_comm]⟩

theorem project [Fintype P] [Nonempty H] (big : ∀ i, budget d ≤ (L i).card)
    (A : Finset P → Prop) (down : ∀ s t, s ⊆ t → A t → A s)
    (low : Pieces (fun t _ => A t) f) (h : Bad L d f) : Built L A f := by
  let S := univ.filter (fun t : Finset P => t.card ≤ d ∧ ¬A t)
  suffices ∀ U ⊆ S, (∀ t, t ∈ U → ∀ r, r ⊆ t → ¬ A r → r ∈ U) → Built L (fun t => A t ∨ t ∈ U) f → Built L A f by
    apply this S (Subset.refl _) (fun t ht r sub no => mem_filter.mpr ⟨mem_univ _,
      (card_le_card sub).trans (mem_filter.mp ht).2.1,no⟩)
    apply h.map
    intro t g hg ht
    exact .one hg ⟨or_iff_not_imp_left.mpr fun no => mem_filter.mpr ⟨mem_univ _,ht.1,no⟩,ht.2⟩
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro us closed bu
    rcases U.eq_empty_or_nonempty with e | ne
    · subst U
      simpa [Built] using bu
    obtain ⟨s,hs,maxs⟩ := exists_max_image U Finset.card ne
    obtain ⟨sz,na⟩ := (mem_filter.mp (us hs)).2
    obtain ⟨g,v,og,ng,bv,eq⟩ := gather bu s
    have mf : Miss s f := low.map fun t _ ht at' => .one ht fun sub => na (down _ _ sub at')
    have mv : Miss s v := by
      apply bv.map
      intro t w hw h
      refine .one hw fun st => ?_
      rcases h.1.1 with a | hu
      · exact na (down _ _ st a)
      · exact h.1.2 (eq_of_subset_of_card_le st (maxs _ hu)).symm
    have mg : Miss s g := by simpa [eq] using mf.sub mv
    have q := drop (fun i _ => (Nat.mul_le_mul sz (Nat.succ_le_succ sz)).trans (big i)) og ng mg
    apply ih _ (erase_ssubset hs) ((erase_subset _ _).trans us)
    · intro t ht r rt no
      obtain ⟨ne,tu⟩ := mem_erase.mp ht
      refine mem_erase.mpr ⟨?_,closed _ tu _ rt no⟩
      rintro rfl
      exact ne (eq_of_subset_of_card_le rt (maxs _ tu)).symm
    rw [eq]
    apply Pieces.plus
    · apply q.map
      intro t w hw h
      refine .one hw ⟨or_iff_not_imp_left.mpr fun no => mem_erase.mpr
        ⟨fun e => h.1.2 (e ▸ Subset.refl _),closed _ hs _ h.1.1 no⟩,h.2⟩
    · apply bv.map
      intro t w hw h
      exact .one hw ⟨h.1.1.imp_right (fun u => mem_erase.mpr ⟨h.1.2,u⟩), h.2⟩

theorem Bad.shrink [Fintype P] [Nonempty H] {k : ℕ} (h : Bad L d f)
    (big : ∀ i, budget d ≤ (L i).card) (a : Low k f) : Bad L k f :=
  project big (fun s => s.card ≤ k) (fun _ _ sub e => (card_le_card sub).trans e) a h

theorem Bad.localize [Fintype P] [Nonempty H] (h : Bad L d f)
    (big : ∀ i, budget d ≤ (L i).card) (a : On s f) : Null L s f := by
  have b := project big (fun t => t ⊆ s) (fun _ _ sub e => sub.trans e)
    (.one a (Subset.refl s)) h
  suffices ∀ g : (P → H) → R, Built L (fun t => t ⊆ s) g → Null L s g from this _ b
  intro g hg
  unfold Built at hg
  induction hg with
  | zero => exact fun _ _ => rfl
  | one _ ht => exact fun x hx => ht.2 x (hx.sub ht.1)
  | plus _ _ ih jh => exact ih.add jh

theorem Bad.product (a : Bad L d f) (b : Low d g) : Bad L (d+d) (f*g) := by
  unfold Bad at a
  induction a with
  | zero => rw [show (0 : (P → H) → R) * g = 0 by ext; simp]; exact .zero
  | @one t u hu ht =>
    unfold Low at b
    induction b with
    | zero => rw [show u * (0 : (P → H) → R) = 0 by ext; simp]; exact .zero
    | @one s v hv hs =>
      refine .one (s := t ∪ s) ?_ ⟨(card_union_le _ _).trans (Nat.add_le_add ht.1 hs),?_⟩
      · intro x y e
        simp only [Pi.mul_apply,(hu.up (subset_union_left (s₂ := s))) x y e,
          (hv.up (subset_union_right (s₁ := t))) x y e]
      · intro x hx
        simp [ht.2 x (hx.sub subset_union_left)]
    | @plus v w _ _ ih jh =>
      rw [show u * (v+w) = u*v + u*w by ext; simp [mul_add]]
      exact Pieces.plus ih jh
  | @plus v w _ _ ih jh =>
    rw [show (v+w) * g = v*g + w*g by ext; simp [add_mul]]
    exact Pieces.plus ih jh

end
end PlatosKey.Reuse
