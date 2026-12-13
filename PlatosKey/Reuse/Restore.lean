module

public import PlatosKey.Reuse.Local

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Remove one level of support. Start with private values, then restore the
discarded list entries one at a time. No division by a cardinality is used. -/
variable {P H R : Type} [CommRing R] {s : Finset P} {L M : P → Finset H}
  {f : (P → H) → R}

theorem extend {x : P → H} {t : Finset P} (h : Legal L s x) (sub : s ⊆ t)
    (big : ∀ i ∈ t, t.card ≤ (L i).card) :
    ∃ y, Legal L t y ∧ ∀ i ∈ s, y i = x i := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    by_cases e : t ⊆ s
    · exact ⟨x,h.sub e,fun _ _ => rfl⟩
    obtain ⟨i,hi,ni⟩ := not_subset.mp e
    have lt := erase_ssubset hi
    have n := card_lt_card lt
    obtain ⟨y,hy,ey⟩ := ih _ lt (subset_erase.mpr ⟨sub,ni⟩)
      (fun j hj => n.le.trans (big j (mem_of_mem_erase hj)))
    obtain ⟨c,hc,no⟩ := not_subset.mp (show ¬ L i ⊆ (t.erase i).image y from
      fun sub => (lt_of_le_of_lt (card_image_le (s := t.erase i) (f := y)) (n.trans_le (big i hi))).not_ge (card_le_card sub))
    refine ⟨fixAt i c y, ⟨?_,?_⟩, ?_⟩
    · intro j hj
      by_cases u : j = i
      · subst j; simpa [fixAt] using hc
      · simpa [fixAt,u] using hy.1 j (mem_erase.mpr ⟨u,hj⟩)
    · intro j hj k hk eq
      by_cases u : j = i <;> by_cases v : k = i
      · exact u.trans v.symm
      · exact False.elim (no (mem_image.mpr ⟨k,mem_erase.mpr ⟨v,hk⟩,by simpa [fixAt,u,v] using eq.symm⟩))
      · exact False.elim (no (mem_image.mpr ⟨j,mem_erase.mpr ⟨u,hj⟩,by simpa [fixAt,u,v] using eq⟩))
      · exact hy.2 (mem_erase.mpr ⟨u,hj⟩) (mem_erase.mpr ⟨v,hk⟩) (by simpa [fixAt,u,v] using eq)
    · intro j hj
      simpa [fixAt,show j ≠ i from fun u => ni (u ▸ hj)] using ey j hj

theorem start [Nonempty H] (big : ∀ i ∈ s, s.card ≤ (L i).card) : ∃ x, Legal L s x := by
  obtain ⟨x,h,_⟩ := extend (L := L) (s := ∅) (x := fun _ => Classical.arbitrary H)
    (by simp [Legal]) (empty_subset _) big
  exact ⟨x,h⟩

def mask (i : P) (a : H) (f : (P → H) → R) :=
  fun x => if x i = a then f x else 0

def away (L : P → Finset H) (a : H) := fun i => (L i).erase a

theorem liftSlice {i : P} (hi : i ∈ s) (a : H) (h : Lower (away L a) (s.erase i) f) :
    Lower L s (mask i a f) := by
  unfold Lower at *
  induction h with
  | zero => rw [show mask i a (0 : (P → H) → R) = 0 by ext; simp [mask]]; exact .zero
  | @one t g hg ht =>
    obtain ⟨⟨ts,nt⟩,n⟩ := ht
    refine .one (s := insert i t) ?_ ⟨⟨insert_subset hi (ts.trans (erase_subset _ _)),?_⟩,?_⟩
    · intro x y e
      simp only [mask, e i (mem_insert_self ..), hg x y fun j hj => e j (mem_insert_of_mem hj)]
    · intro e
      apply nt
      intro j hj
      exact (mem_insert.mp (e (mem_of_mem_erase hj))).resolve_left (mem_erase.mp hj).1
    · intro x hx
      by_cases eq : x i = a
      · have tt := hx.sub (subset_insert i t)
        have z : Legal (away L a) t x := by
          refine ⟨fun j hj => mem_erase.mpr ⟨?_,tt.1 j hj⟩,tt.2⟩
          intro e
          exact (mem_erase.mp (ts hj)).1 (hx.2 (mem_insert_of_mem hj) (mem_insert_self ..) (e.trans eq.symm))
        simp [mask,eq,n x z]
      · simp [mask,eq]
  | @plus g u _ _ ih jh =>
    rw [show mask i a (g+u) = mask i a g + mask i a u by ext x; by_cases e : x i = a <;> simp [mask,e]]
    exact ih.plus jh

/-- Separate the terms which see the newly admitted entry. -/
theorem peel (i : P) (a : H) (e : ∀ j b, b ∈ M j → b ∈ L j ∨ (j = i ∧ b = a))
    (h : Lower L s f) :
    ∃ g u, Lower M s g ∧ On (s.erase i) u ∧ Miss (s.erase i) u ∧ f = g + mask i a u := by
  unfold Lower at h
  induction h with
  | zero =>
    exact ⟨0,0,.zero,fun _ _ _ => rfl,.zero,by ext; simp [mask]⟩
  | @one t g hg ht =>
    obtain ⟨⟨ts,nt⟩,n⟩ := ht
    by_cases it : i ∈ t
    · refine ⟨fun x => if x i = a then 0 else g x, fun x => g (fixAt i a x),
        .one (s := t) ?_ ⟨⟨ts,nt⟩,?_⟩, (fixed hg _ _).up (erase_subset_erase _ ts),
        .one (fixed hg i a) ?_, ?_⟩
      · intro x y h
        simp only [h i it,hg x y h]
      · intro x hx
        dsimp only
        split
        · rfl
        · rename_i ne
          refine n x ⟨fun j hj => (e _ _ (hx.1 j hj)).resolve_right ?_,hx.2⟩
          rintro ⟨rfl,eq⟩
          exact ne eq
      · intro h
        exact nt fun j hj => by
          by_cases ji : j = i
          · exact ji.symm ▸ it
          · exact mem_of_mem_erase (h (mem_erase.mpr ⟨ji,hj⟩))
      · ext x
        by_cases ha : x i = a
        · have r : fixAt i a x = x := by
            ext j; by_cases u : j = i <;> simp [fixAt,u,ha]
          simp [mask,ha,r]
        · simp [mask,ha]
    · refine ⟨g,0,.one hg ⟨⟨ts,nt⟩,?_⟩,fun _ _ _ => rfl,.zero,by ext; simp [mask]⟩
      intro x hx
      refine n x ⟨fun j hj => (e _ _ (hx.1 j hj)).resolve_right ?_,hx.2⟩
      exact fun h => it (h.1 ▸ hj)
  | plus _ _ ih jh =>
    obtain ⟨g,u,hg,hu,mu,rfl⟩ := ih
    obtain ⟨k,v,hk,hv,mv,rfl⟩ := jh
    refine ⟨g+k,u+v,Pieces.plus hg hk,hu.add hv,Pieces.plus mu mv,?_⟩
    ext x
    by_cases e : x i = a <;> simp [mask,e]; ring

def budget (n : ℕ) := n*(n+1)

theorem drop [Nonempty H] (big : ∀ i ∈ s, budget s.card ≤ (L i).card)
    (hf : On s f) (nf : Null L s f) (mf : Miss s f) : Lower L s f := by
  induction s using Finset.strongInductionOn generalizing L f with
  | _ s ih =>
    have enough (i) (hi : i ∈ s) : s.card ≤ (L i).card :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < s.card+1)).trans (big i hi)
    obtain ⟨a,ha⟩ := start enough
    let base (i : P) := L i \ (s.erase i).image a
    let dom (u : Finset (P × H)) (i : P) := (L i).filter fun b => b ∈ base i ∨ (i,b) ∈ u
    have sub (u) (i) : dom u i ⊆ L i := filter_subset _ _
    have init (u) (i) : base i ⊆ dom u i :=
      fun b hb => mem_filter.mpr ⟨(mem_sdiff.mp hb).1,.inl hb⟩
    have all (u : Finset (P × H)) (us : ∀ z ∈ u, z.1 ∈ s) : Lower (dom u) s f := by
      induction u using Finset.induction_on with
      | empty =>
        apply private_drop (a := a) _ hf (fun x hx => nf x ⟨fun i hi => sub _ _ (hx.1 i hi),hx.2⟩) mf
        · intro i hi
          constructor
          · refine init _ _ (mem_sdiff.mpr ⟨ha.1 i hi,?_⟩)
            rintro e
            obtain ⟨j,hj,he⟩ := mem_image.mp e
            exact (mem_erase.mp hj).1 (ha.2 (mem_of_mem_erase hj) hi he)
          · intro j _ ne h
            have b : a i ∈ base j := by simpa using (mem_filter.mp h).2
            exact (mem_sdiff.mp b).2 (mem_image_of_mem a (mem_erase.mpr ⟨Ne.symm ne,hi⟩))
      | @insert z u _ rec =>
        obtain ⟨i,c⟩ := z
        have hi : i ∈ s := us (i,c) (mem_insert_self ..)
        let M := dom (insert (i,c) u)
        have new (j b) (h : b ∈ M j) : b ∈ dom u j ∨ j = i ∧ b = c := by
          simp [M,dom] at h ⊢
          grind
        obtain ⟨g,v,hg,hv,mv,eq⟩ := peel i c new (rec fun z hz => us z (mem_insert_of_mem hz))
        by_cases hc : c ∈ M i
        · have vg : Null (away M c) (s.erase i) v := by
            intro x hx
            let y := fixAt i c x
            have good : Legal M s y := by
              constructor
              · intro j hj
                by_cases ji : j = i
                · simp [y,fixAt,ji,hc]
                · simpa [y,fixAt,ji] using (mem_erase.mp (hx.1 j (mem_erase.mpr ⟨ji,hj⟩))).2
              · intro j hj k hk h
                by_cases b : j = i <;> by_cases d : k = i
                · exact b.trans d.symm
                · exact False.elim ((mem_erase.mp (hx.1 k (mem_erase.mpr ⟨d,hk⟩))).1
                    (by simpa [y,fixAt,b,d] using h.symm))
                · exact False.elim ((mem_erase.mp (hx.1 j (mem_erase.mpr ⟨b,hj⟩))).1
                    (by simpa [y,fixAt,b,d] using h))
                · exact hx.2 (mem_erase.mpr ⟨b,hj⟩) (mem_erase.mpr ⟨d,hk⟩)
                    (by simpa [y,fixAt,b,d] using h)
            have gy : g y = 0 := by
              suffices ∀ w : (P → H) → R, Lower M s w → w y = 0 from this g hg
              intro w hw
              unfold Lower at hw
              induction hw with
              | zero => rfl
              | one _ h => exact h.2 _ (good.sub h.1.1)
              | plus _ _ p q => simp [p,q]
            have vy : v y = v x := hv y x fun j hj => ite_eq_right (mem_erase.mp hj).1
            have fy := nf y ⟨fun j hj => sub _ _ (good.1 j hj),good.2⟩
            rw [eq, Pi.add_apply, gy, zero_add, mask, ite_eq_left (by simp [y,fixAt]), vy] at fy
            exact fy
          have sz (j) (hj : j ∈ s.erase i) : budget (s.erase i).card ≤ (away M c j).card := by
            have b := big j (mem_of_mem_erase hj)
            have b1 := card_le_card (init (insert (i,c) u) j)
            have b2 := le_card_sdiff ((s.erase j).image a) (L j)
            have b3 := card_image_le (f := a) (s := s.erase j)
            have b4 := card_le_card (erase_subset j s)
            have b6 := pred_card_le_card_erase (s := M j) (a := c)
            change (base j).card ≤ (M j).card at b1
            change (L j).card - _ ≤ (base j).card at b2
            have sm : (s.erase i).card + 1 = s.card := card_erase_add_one hi
            unfold away budget
            simp only [Nat.mul_add,Nat.mul_one]
            unfold budget at b
            rw [← sm] at b
            simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at b
            omega
          rw [eq]
          exact Pieces.plus hg (liftSlice hi c (ih _ (erase_ssubset hi) sz hv vg mv))
        · apply (rec fun z hz => us z (mem_insert_of_mem hz)).map
          intro t w hw h
          refine .one hw ⟨h.1, fun x hx => h.2 x ⟨fun j hj => (new _ _ (hx.1 j hj)).resolve_right ?_,hx.2⟩⟩
          rintro ⟨rfl,rfl⟩
          exact hc (hx.1 _ hj)
    let u := s.biUnion fun i => (L i).image (fun b => (i,b))
    apply (all u ?_).map
    · intro t w hw h
      refine .one hw ⟨h.1,fun x hx => h.2 x ⟨fun j hj => mem_filter.mpr ⟨hx.1 j hj,.inr ?_⟩,hx.2⟩⟩
      exact mem_biUnion.mpr ⟨j,h.1.1 hj,mem_image.mpr ⟨x j,hx.1 j hj,rfl⟩⟩
    · intro z hz
      obtain ⟨i,hi,he⟩ := mem_biUnion.mp hz
      obtain ⟨b,_,rfl⟩ := mem_image.mp he
      exact hi

end
end PlatosKey.Reuse
