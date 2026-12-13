module

public import PlatosKey.Reuse.Invariant

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! A line survives the fixed matching only if fewer than 4b pigeons can
each satisfy it in at least 4b ways. Test the line on those pigeons and
turn all remaining literals into list restrictions. -/
variable {P H V : Type} [Fintype P] [Fintype H] {b d : ℕ}
  {Φ : Finset (Clause V)} {B : Finset (Block V)} {c : Block V}
  {U : Finset P} {a : P → H} {e : View V P H}

def ways (e : View V P H) (c : Block V) (i : P) : Finset H :=
  univ.filter fun j => ∃ v ∈ c.vars, e.owner v = i ∧ e.read v j ≠ c.pat v

def heavy (e : View V P H) (b : ℕ) (c : Block V) : Finset P :=
  univ.filter fun i => 4*b ≤ (ways e c i).card

def Killed (e : View V P H) (U : Finset P) (a : P → H) (c : Block V) :=
  ∃ i ∈ U, a i ∈ ways e c i

def Core (e : View V P H) (b : ℕ) (U : Finset P) (a : P → H) (c : Block V) :=
  ∃ s : Finset P, s.card ≤ 4*b ∧
    ∀ x, Set.InjOn x ↑(U ∪ s) → (∀ i ∈ U, x i = a i) → ¬c.hit (e.word x)

omit [Fintype P] in
theorem killed_core (h : Killed e U a c) : Core e b U a c := by
  obtain ⟨i,hi,k⟩ := h
  obtain ⟨v,hv,ev,ne⟩ := (mem_filter.mp k).2
  refine ⟨∅,by simp,fun x _ ag hit => ne ?_⟩
  simpa [View.word,ev,ag i hi] using hit v hv

theorem core_step [Nonempty H] (sz : Fintype.card H = 16*b) (db : d ≤ b)
    (cap : budget (d+d) ≤ b) (pos : 0 < b) (small : U.card ≤ b)
    (cores : ∀ q, Known Φ B q → Core e b U a q)
    (light : (heavy e b c).card < 4*b) (learn : Learn Φ d B c) :
    Core e b U a c := by
  refine ⟨heavy e b c,light.le,?_⟩
  intro x inj ag hit
  let T := U ∪ heavy e b c
  have nT : T.card ≤ 5*b := (card_union_le _ _).trans (by omega)
  let F := fun i => if i ∈ T then ∅ else ways e c i
  let L := fun i => (univ : Finset H) \ (T.image x ∪ F i)
  have big (i) : 7*b ≤ (L i).card := by
    have nf : (F i).card ≤ 4*b := by
      unfold F
      split
      · simp
      · rename_i ni
        exact le_of_not_ge fun u => ni (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u⟩))
    apply le_trans _ (le_card_sdiff _ _)
    rw [card_univ,sz]
    have h := (card_union_le (T.image x) (F i)).trans (Nat.add_le_add (card_image_le.trans nT) nf)
    omega
  let E : View V P H := ⟨e.owner,fun v h => e.read v (if e.owner v ∈ T then x (e.owner v) else h)⟩
  apply no_learn (e := E) (L := L) (fun i => le_trans (by omega) (big i)) _ learn
  intro q k t nt y hy
  obtain ⟨s,ns,valid⟩ := cores _ k
  have n : (t ∪ s).card ≤ 7*b := (card_union_le _ _).trans (by omega)
  obtain ⟨z,hz,ez⟩ := extend hy subset_union_left (fun i _ => n.trans (big i))
  have inh (i) : (L i).Nonempty := card_pos.mp (lt_of_lt_of_le (by omega) (big i))
  let u := fun i => if i ∈ t ∪ s then z i else (inh i).choose
  have eu (i) (hi : i ∈ t ∪ s) : u i = z i := ite_eq_left hi
  have lu (i) : u i ∈ L i := by
    by_cases hi : i ∈ t ∪ s
    · rw [eu i hi]; exact hz.1 i hi
    · simpa only [u,ite_eq_right hi] using (inh i).choose_spec
  let w := fun i => if i ∈ T then x i else u i
  have dis (j i) (hi : i ∈ T) : u j ≠ x i := by
    intro eq
    exact (mem_sdiff.mp (lu j)).2 (mem_union_left _ (mem_image.mpr ⟨i,hi,eq.symm⟩))
  have wi : Set.InjOn w ↑(U ∪ s) := by
    intro i hi j hj h
    have mem (p) (hp : p ∈ U ∪ s) (no : p ∉ T) : p ∈ t ∪ s :=
      mem_union_right _ ((mem_union.mp hp).resolve_left fun e => no (mem_union_left _ e))
    by_cases pi : i ∈ T <;> by_cases pj : j ∈ T
    · exact inj pi pj (by simpa [w,pi,pj] using h)
    · exact False.elim (dis j i pi (by simpa [w,pi,pj] using h.symm))
    · exact False.elim (dis i j pj (by simpa [w,pi,pj] using h))
    · exact hz.2 (mem i hi pi) (mem j hj pj)
        (by simpa [w,pi,pj,eu i (mem i hi pi),eu j (mem j hj pj)] using h)
  refine ⟨e.word w,?_,valid w wi (fun i hi => (ite_eq_left (show i ∈ T from mem_union_left _ hi)).trans
    (ag i hi)),?_⟩
  · intro v hv
    by_cases p : e.owner v ∈ T
    · simpa [View.word,w,p] using hit v hv
    · have ne : u (e.owner v) ∉ ways e c (e.owner v) := by
        intro h
        exact (mem_sdiff.mp (lu (e.owner v))).2 (mem_union_right _ (by simpa [F,p] using h))
      simp only [View.word,w,ite_eq_right p]
      exact Classical.byContradiction fun no => ne (mem_filter.mpr ⟨mem_univ _,v,hv,rfl,no⟩)
  · intro v hv
    change e.owner v ∈ t at hv
    simp only [View.word,E,w,eu _ (mem_union_left s hv),ez _ hv]

def Encodes (Φ : Finset (Clause V)) (e : View V P H) :=
  ∀ c ∈ Φ, ∃ s : Finset P, s.card ≤ 3 ∧ ∀ x, Set.InjOn x ↑s → ¬c.fails (e.word x)

theorem bottleneck [Nonempty H] (sz : Fintype.card H = 16*b) (db : d ≤ b)
    (cap : budget (d+d) ≤ b) (pos : 0 < b) (small : U.card ≤ b) (inj : Set.InjOn a ↑U)
    (enc : Encodes Φ e) (ref : Refutes Φ d B) :
    ∃ c ∈ B, 4*b ≤ (heavy e b c).card ∧ ¬Killed e U a c := by
  by_contra! no
  have all (D : Finset (Block V)) (r : Run Φ d D) (sub : D ⊆ B) : ∀ q ∈ D, Core e b U a q := by
    induction r with
    | nil => simp
    | @step D q _ l ih =>
      have m := ih ((subset_insert _ _).trans sub)
      intro z hz
      rcases mem_insert.mp hz with rfl | h
      · by_cases wide : 4*b ≤ (heavy e b z).card
        · exact killed_core (no z (sub (mem_insert_self ..)) wide)
        apply core_step sz db cap pos small _ (lt_of_not_ge wide) l
        intro c kc
        rcases kc with ⟨r,hr,rfl⟩ | old
        · obtain ⟨s,ns,t⟩ := enc r hr
          exact ⟨s,by omega,fun x hi _ => t x (hi.mono (show (↑s : Set P) ⊆ ↑(U ∪ s) from subset_union_right))⟩
        · exact m _ old
      · exact m _ h
  obtain ⟨s,n,h⟩ := all B ref.1 (Subset.refl _) _ ref.2
  let L := fun _ : P => (univ : Finset H)
  have hn : (U ∪ s).card ≤ 16*b := (card_union_le _ _).trans (by omega)
  obtain ⟨x,hx,ag⟩ := extend (L := L) (s := U) (x := a) ⟨fun _ _ => mem_univ _,inj⟩
    subset_union_left (fun i _ => by simpa [L,sz] using hn)
  exact h x hx.2 ag (by simp [bot,Block.hit])

end
end PlatosKey.Reuse
