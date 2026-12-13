module

public import PlatosKey.Unique.Calculus

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Finite strict compiler with deterministic auxiliary values. Each small
test is protected either unconditionally or by covering one pigeon. -/
variable {P H V : Type} {E : Word P → Choice P H → Word V} {G : Graph P H}
  {C : Finset (Word P)} {p q : Word V → Prop} {m n : ℕ}

def Model (Φ : Finset (Clause V)) (w : Word V) := ∀ c ∈ Φ, ¬ c.fails w

def Bank (G : Graph P H) (C : Finset (Word P)) (E : Word P → Choice P H → Word V)
    (p : Word V → Prop) (m : ℕ) :=
  ∃ Φ : Finset (Clause V), Φ.card ≤ 8*m ∧ (∀ w, Model Φ w ↔ p w) ∧
    ∀ z ∈ C, ∀ c ∈ Φ, Holds G 1 (E z) (input c)

theorem Bank.and (a : Bank G C E p m) (b : Bank G C E q n) :
    Bank G C E (fun w => p w ∧ q w) (m+n) := by
  obtain ⟨F,r,i,h⟩ := a
  obtain ⟨J,s,j,k⟩ := b
  refine ⟨F ∪ J,(card_union_le _ _).trans (by omega),fun w => ?_,fun z hz c hc =>
    (mem_union.mp hc).elim (h z hz c) (k z hz c)⟩
  dsimp only
  rw [← i,← j]
  simp only [Model,mem_union]
  grind

theorem Bank.up (a : Bank G C E p m) (h : m ≤ n) : Bank G C E p n := by
  obtain ⟨F,r,i,e⟩ := a
  exact ⟨F,r.trans (Nat.mul_le_mul_left _ h),i,e⟩

theorem Bank.all {I : Type} [Fintype I] (f : I → Word V → Prop)
    (h : ∀ i, Bank G C E (f i) n) : Bank G C E (fun w => ∀ i, f i w) (Fintype.card I*n) := by
  choose F size valid safe using h
  refine ⟨univ.biUnion F,card_biUnion_le.trans ?_,?_,?_⟩
  · exact (sum_le_sum (s := univ) fun i _ => size i).trans (by simp; exact le_of_eq (by ring))
  · intro w
    simp only [← valid,Model,mem_biUnion,mem_univ,true_and]
    grind
  · intro z hz c hc
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hc
    exact safe i z hz _ hi

theorem tiny [Fintype V] (big : 3 ≤ Fintype.card V) (t : Finset V) (nt : t.card ≤ 3)
    (loc : Reads id t p)
    (safe : ∀ z ∈ C, ∃ s : Finset P, s.card ≤ 1 ∧ ∀ x, Covers G s x → p (E z x)) :
    Bank G C E p 1 := by
  obtain ⟨u,tu,_,nu⟩ := exists_subsuperset_card_eq (subset_univ t) nt (by simpa)
  let ext := fun (x : ↥u → Bool) (i : V) => if h : i ∈ u then x ⟨i,h⟩ else false
  let cl := fun x => Clause.mk u nu (ext x)
  let F := (univ.filter (fun x => ¬ p (ext x))).image cl
  have sound (w) (hw : p w) : Model F w := by
    intro c hc hit
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hx).2 ((loc.mono tu w (ext x) hit) ▸ hw)
  refine ⟨F,?_,fun w => ⟨?_,sound w⟩,?_⟩
  · have b : F.card ≤ Fintype.card (↥u → Bool) := card_image_le.trans (card_le_univ _)
    simpa [nu] using b
  · intro m
    by_contra h
    let v := fun i : ↥u => w i.val
    have hit : (cl v).fails w := by
      intro i hi
      change i ∈ u at hi
      change w i = ext v i
      simp [ext,hi,v]
    have nf : ¬ p (ext v) := by rw [← loc.mono tu w _ hit]; exact h
    exact m (cl v) (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,nf⟩)) hit
  · intro z hz c hc
    obtain ⟨s,ns,a⟩ := safe z hz
    exact ⟨s,ns,fun x hx => sound _ (a x hx) c hc⟩

theorem atom [Fintype V] (big : 3 ≤ Fintype.card V) (t : Finset V) (nt : t.card ≤ 3)
    (loc : Reads id t p) (safe : ∀ z ∈ C, ∀ x, p (E z x)) : Bank G C E p 1 :=
  tiny big t nt loc (fun z hz => ⟨∅,by simp,fun x _ => safe z hz x⟩)

theorem triple (x y z : V) : ({x,y,z} : Finset V).card ≤ 3 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))

end
end PlatosKey.Unique
