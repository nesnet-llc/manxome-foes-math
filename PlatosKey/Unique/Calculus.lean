module

public import PlatosKey.Unique.Algebra

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! We use the previous guarded calculus. Only exported blocks are bounded.
Inside a proof the supports of sums are unrestricted. For a pinned calculation
the whole equation is multiplied by the indicator of the pins. -/
variable {V H P R : Type} {G : Graph P H} {d r : ℕ} {Φ : Finset (Clause V)}
  {σ : Choice P H → Word V} {B : Finset (Block V)} {c : Block V}

def Holds (G : Graph P H) (r : ℕ) (σ : Choice P H → Word V) (c : Block V) :=
  ∃ s : Finset P, s.card ≤ r ∧ ∀ x, Covers G s x → ¬ c.hit (σ x)

def guard [Zero R] (σ : Choice P H → Word V) (c : Block V) (f : Word V → R) :=
  fun x => if c.hit (σ x) then f (σ x) else 0

theorem scope (m : LocalMap σ 6) (hc : c.vars.card ≤ d)
    {t : Finset V} (ht : t.card ≤ d) :
    ∃ T : Finset H, T.card ≤ 12*d ∧
      ∀ {L : Type} [Zero L] {f : Word V → L}, On t f → On T (guard σ c f) := by
  obtain ⟨T,nt,e⟩ := m.joint (c.vars ∪ t)
  have u := (card_union_le _ _).trans (Nat.add_le_add hc ht)
  refine ⟨T,nt.trans (by omega),?_⟩
  intro L inst f h x y eq
  have z : c.hit (σ x) ↔ c.hit (σ y) := forall_congr' fun v =>
    forall_congr' fun hv => by rw [e _ _ eq v (mem_union_left _ hv)]
  simp only [guard,z,h _ _ fun i hi => e _ _ eq i (mem_union_right _ hi)]

theorem low_guard [CommRing R] (m : LocalMap σ 6) (hc : c.vars.card ≤ d)
    {f : Word V → R} (h : Low d f) : Low (12*d) (guard σ c f) := by
  unfold Low at *
  induction h with
  | zero =>
    rw [show guard σ c (0 : Word V → R) = 0 by ext; simp [guard]]
    exact .zero
  | one a n =>
    obtain ⟨_,nt,q⟩ := scope m hc n
    exact .one (q a) nt
  | @plus u v _ _ x y =>
    rw [show guard σ c (u+v) = guard σ c u + guard σ c v by
      ext w; by_cases z : c.hit (σ w) <;> simp [guard,z]]
    exact x.plus y

variable [Fintype P] [Fintype H]

theorem invariant [CommRing R] (a : Sparse G) (b : Expands G (r+r)) (cap : 18*d ≤ r)
    (m : LocalMap σ 6) (known : ∀ q, Known Φ B q → Holds G r σ q)
    (hc : c.vars.card ≤ d) {f : Word V → R} (h : Derive Φ B c d f) :
    Error G r (12*d) (guard σ c f) := by
  induction h with
  | @seed _ _ _ f q k n read imp =>
    obtain ⟨s,ns,p⟩ := known q k
    obtain ⟨_,nt,loc⟩ := scope m hc n
    refine .one ns (.one (loc read) nt) ?_
    intro x hx
    by_cases u : c.hit (σ x)
    · rw [guard,ite_eq_left u]
      exact Classical.byContradiction fun ne => p x hx (imp _ u ne)
    · simp [guard,u]
  | @add _ _ f g _ _ i j =>
    rw [show guard σ c (f+g) = guard σ c f + guard σ c g by
      ext w; by_cases z : c.hit (σ w) <;> simp [guard,z]]
    exact Waste.add i j
  | @mul _ _ f g _ l prod ih =>
    have raw := (ih.times (m.low l)).widen (b := r) (by omega)
    have eq : guard σ c f * (g ∘ σ) = guard σ c (f*g) := by
      ext w; by_cases z : c.hit (σ w) <;> simp [guard,z]
    rw [eq] at raw
    exact project (A := fun s => s.card ≤ 12*d) a b raw (low_guard m hc prod)
  | @change _ _ _ _ f g t _ n p q imp ih =>
    obtain ⟨T,nt,loc⟩ := scope m hc n
    obtain ⟨S,ns,van⟩ := Error.support a b ih (by omega) (nt.trans (by omega)) (loc p)
    refine .one ns (.one (loc q) nt) ?_
    intro x hx
    by_cases u : c.hit (σ x)
    · rw [guard,ite_eq_left u]
      exact imp _ (by simpa [guard,u] using van x hx)
    · simp [guard,u]
  | @linear _ _ _ _ f k z add _ ih =>
    have eq : k ∘ guard σ c f = guard σ c (k ∘ f) := by
      ext x; by_cases u : c.hit (σ x) <;> simp [guard,z,u]
    rw [← eq]
    exact ih.linear k z add

def Short (d : ℕ) (B : Finset (Block V)) := ∀ c ∈ B, c.vars.card ≤ d

theorem valid (a : Sparse G) (b : Expands G (r+r)) (cap : 18*d ≤ r)
    (m : LocalMap σ 6) (ax : ∀ q ∈ Φ, Holds G r σ (input q))
    (run : Run Φ d B) (width : Short d B) :
    ∀ q, Known Φ B q → Holds G r σ q := by
  induction run with
  | nil =>
    rintro q (⟨p,hp,rfl⟩ | h)
    · exact ax _ hp
    · simp at h
  | @step D c _ l ih =>
    have hc := width c (mem_insert_self ..)
    specialize ih (fun q h => width q (mem_insert_of_mem h))
    intro q k
    rcases k with old | new
    · exact ih q (.inl old)
    rcases mem_insert.mp new with rfl | old
    · obtain ⟨K,inst,v,nv,der⟩ := l
      have e := invariant a b cap m ih hc der
      obtain ⟨t,nt,loc⟩ := scope m hc (show (∅ : Finset V).card ≤ d by simp)
      obtain ⟨S,ns,p⟩ := Error.support a b e (by omega) (nt.trans (by omega))
        (loc (f := fun _ => v) (fun _ _ _ => rfl))
      exact ⟨S,ns,fun x hx hit => nv (by simpa [guard,hit] using p x hx)⟩
    · exact ih q (.inr old)

/-- The memory, intermediate fields and number of rounds may depend on
the equation. Only its final coefficient ring is fixed. -/
def Proves [CommRing R] (Φ : Finset (Clause V)) (d : ℕ) (f : Word V → R) :=
  ∃ B, Run Φ d B ∧ Short d B ∧ Derive Φ B (bot V) d f

theorem certified [CommRing R] (a : Sparse G) (b : Expands G (r+r)) (cap : 18*d ≤ r)
    (m : LocalMap σ 6) (ax : ∀ q ∈ Φ, Holds G r σ (input q))
    {f : Word V → R} (h : Proves Φ d f) : Error G r r (f ∘ σ) := by
  obtain ⟨D,run,s,der⟩ := h
  have e := invariant a b cap m (valid a b cap m ax run s) (by simp [bot]) der
  rw [show guard σ (bot V) f = f ∘ σ by ext; simp [guard,bot,Block.hit]] at e
  exact e.widen (by omega)

end
end PlatosKey.Unique
