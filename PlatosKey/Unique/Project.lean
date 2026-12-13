module

public import PlatosKey.Unique.Graph

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! A sum of polynomials individually vanishing on small groups of rows.
The support family limits the individual monomials in each polynomial.
Removing one maximal scope does not increase the row budget. -/

variable {P H K : Type} [CommRing K] {G : Graph P H} {r d : ℕ}
  {A B : Finset H → Prop} {f g : Choice P H → K} {T : Finset H} {S : Finset P}

def Space (A : Finset H → Prop) (f : Choice P H → K) := Pieces (fun t _ => A t) f

inductive Waste (G : Graph P H) (r : ℕ) (A : Finset H → Prop) : (Choice P H → K) → Prop
  | one {s : Finset P} {u : Choice P H → K} :
    s.card ≤ r → Space A u → Vanish G s u → Waste G r A u
  | add {u v : Choice P H → K} : Waste G r A u → Waste G r A v → Waste G r A (u+v)

def Error (G : Graph P H) (r d : ℕ) (f : Choice P H → K) :=
  Waste G r (fun t => t.card ≤ d) f

theorem Space.sub (x : Space A f) (y : Space A g) : Space A (f-g) := by
  rw [sub_eq_add_neg]
  apply Pieces.plus x
  unfold Space at y
  induction y with
  | zero => rw [neg_zero]; exact .zero
  | one ht h => exact .one (fun x y e => congrArg Neg.neg (ht x y e)) h
  | plus _ _ a b => rw [neg_add]; exact a.plus b

theorem Space.pull (q : Space A f) (σ : Choice P H → Choice P H)
    (keep : ∀ x i, i ∈ T → σ x i = x i) (pt : ∀ x y i, x i = y i → σ x i = σ y i) :
    Space (fun t => A t ∧ t ≠ T) (f - f ∘ σ) := by
  unfold Space at *
  induction q with
  | zero => rw [show (0 : Choice P H → K) - (0 : Choice P H → K) ∘ σ = 0 by ext; simp]; exact .zero
  | @one t u ht m =>
    by_cases h : t = T
    · subst t
      have eq : u ∘ σ = u := funext fun x => ht _ _ (keep x)
      rw [eq,sub_self]; exact .zero
    exact .one (s := t) (fun x y e => congrArg₂ (· - ·) (ht x y e)
      (ht _ _ (fun j hj => pt _ _ _ (e j hj)))) ⟨m,h⟩
  | @plus u v _ _ a b =>
    rw [show u+v - (u+v) ∘ σ = (u-u ∘ σ) + (v-v ∘ σ) by ext; simp; ring]
    exact a.plus b

theorem separate (big : ∀ s : Finset P, s.card ≤ r → Closed G T s → s ⊆ S)
    (h : Waste G r A f) :
    ∃ u v, Waste G r (fun t => A t ∧ t ≠ T) u ∧ Vanish G S v ∧ f = u + v := by
  induction h with
  | @one s f n q z =>
    obtain ⟨σ,k,p,c,same⟩ := peel S big n
    refine ⟨f - f ∘ σ, f ∘ σ,?_,fun x hx => z _ (c x hx),by rw [sub_add_cancel]⟩
    exact .one n (q.pull σ k p) (fun x hx => sub_eq_zero.mpr
      ((z _ hx).trans (z _ (same x hx)).symm))
  | add _ _ ih jh =>
    obtain ⟨a,b,p,q,rfl⟩ := ih
    obtain ⟨u,v,k,l,rfl⟩ := jh
    exact ⟨a+u,b+v,p.add k,fun x hx => by simp [q x hx,l x hx],by rw [add_add_add_comm]⟩

theorem Waste.space (h : Waste G r A f) : Space A f := by
  induction h with
  | one _ p _ => exact p
  | add _ _ p q => exact Pieces.plus p q

theorem project [Fintype H] [Fintype P] (small : Sparse G) (ex : Expands G (r+r))
    (h : Error G r r f) (low : Space A f) :
    Waste G r A f := by
  let W := univ.filter (fun t : Finset H => t.card ≤ r ∧ ¬A t)
  suffices ∀ U ⊆ W, Waste G r (fun t => A t ∨ t ∈ U) f → Waste G r A f by
    apply this W (Subset.refl _)
    suffices ∀ g : Choice P H → K, Error G r r g → Waste G r (fun t => A t ∨ t ∈ W) g from this _ h
    intro g q
    unfold Error at q
    induction q with
    | one n p v =>
      exact .one n (p.map fun t _ ht m => .one ht (or_iff_not_imp_left.mpr (fun no => mem_filter.mpr ⟨mem_univ _,m,no⟩))) v
    | add _ _ a b => exact a.add b
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro uw w
    rcases U.eq_empty_or_nonempty with e | ne
    · subst U
      simpa using w
    obtain ⟨T,ht⟩ := ne
    obtain ⟨n,na⟩ := (mem_filter.mp (uw ht)).2
    obtain ⟨S,sz,_,big⟩ := closure small ex n
    obtain ⟨u,v,hu,hv,eq⟩ := separate big w
    have lift (g : Choice P H → K) (waste : Waste G r (fun t => (A t ∨ t ∈ U) ∧ t ≠ T) g) : Waste G r (fun t => A t ∨ t ∈ U.erase T) g := by
      induction waste with
      | one m q z =>
        exact .one m (q.map fun t _ ht b => .one ht
          (b.1.imp_right (fun e => mem_erase.mpr ⟨b.2,e⟩))) z
      | add _ _ a b => exact a.add b
    have hnew := lift u hu
    have vu : v = f - u := by rw [eq,add_sub_cancel_left]
    have lf : Space (fun t => A t ∨ t ∈ U.erase T) f :=
      low.map fun _ _ ht p => .one ht (.inl p)
    have vl : Space (fun t => A t ∨ t ∈ U.erase T) v := vu.symm ▸ lf.sub hnew.space
    apply ih _ (erase_ssubset ht) ((erase_subset _ _).trans uw)
    rw [eq]
    exact hnew.add (.one sz vl hv)

theorem Error.localize [Fintype H] [Fintype P] (small : Sparse G) (ex : Expands G (r+r))
    (h : Error G r r f) (on : On T f) (big : ∀ s : Finset P, s.card ≤ r → Closed G T s → s ⊆ S) :
    Vanish G S f := by
  have w := project (A := fun t => t ⊆ T) small ex h
    (.one on (Subset.refl _))
  clear h on
  induction w with
  | @one s u n p z =>
    obtain ⟨σ,k,_,c,_⟩ := peel S big n
    have eq : u ∘ σ = u := by
      clear z
      unfold Space at p
      induction p with
      | zero => rfl
      | one a b => exact funext fun x => a _ _ fun i hi => k x i (b hi)
      | plus _ _ a b => exact congrArg₂ (· + ·) a b
    exact fun x hx => (congrFun eq.symm x).trans (z _ (c x hx))
  | add _ _ a b => exact fun x hx => by simp [a x hx,b x hx]

end
end PlatosKey.Unique
