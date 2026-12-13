module

public import PlatosKey.Reuse.Project

@[expose] public section
namespace PlatosKey.Reuse
open Finset
open scoped Classical
noncomputable section

/-! Clause learning with unrestricted reuse. A Block forbids a partial assignment.
The inner proof works under that assignment and can freely switch rings on
local consequences. Cost counts even a very long inner proof as just one block. -/

variable {V : Type} {d : ℕ}

structure Block (V : Type) where
  vars : Finset V
  pat : Word V

def Block.hit (c : Block V) (x : Word V) := ∀ v ∈ c.vars, x v = c.pat v

def input (c : Clause V) : Block V := ⟨c.vars,c.pattern⟩

def bot (V : Type) : Block V := ⟨∅,fun _ => false⟩

def Known (Φ : Finset (Clause V)) (B : Finset (Block V)) (c : Block V) :=
  (∃ a ∈ Φ, input a = c) ∨ c ∈ B

variable {Φ : Finset (Clause V)} {B : Finset (Block V)} {c : Block V}
  {R S : Type} [CommRing R] [CommRing S]

inductive Derive (Φ : Finset (Clause V)) (B : Finset (Block V)) (c : Block V) (d : ℕ) :
    {R : Type} → [CommRing R] → (Word V → R) → Prop
  | seed {R : Type} [CommRing R] {t : Finset V} {f : Word V → R} {b : Block V} :
      Known Φ B b → t.card ≤ d → On t f →
      (∀ w, c.hit w → f w ≠ 0 → b.hit w) → Derive Φ B c d f
  | add {R : Type} [CommRing R] {f g : Word V → R} :
      Derive Φ B c d f → Derive Φ B c d g → Derive Φ B c d (f+g)
  | mul {R : Type} [CommRing R] {f g : Word V → R} :
      Derive Φ B c d f → Low d g → Low d (f*g) → Derive Φ B c d (f*g)
  | change {R S : Type} [CommRing R] [CommRing S] {f : Word V → R} {g : Word V → S}
      {t : Finset V} :
      Derive Φ B c d f → t.card ≤ d → On t f → On t g →
      (∀ w, f w = 0 → g w = 0) → Derive Φ B c d g
  | linear {R S : Type} [CommRing R] [CommRing S] {f : Word V → R} (a : R → S) :
      a 0 = 0 → (∀ u v, a (u+v) = a u + a v) → Derive Φ B c d f → Derive Φ B c d (a ∘ f)

def Learn (Φ : Finset (Clause V)) (d : ℕ) (B : Finset (Block V)) (c : Block V) :=
  ∃ (R : Type) (_ : CommRing R) (b : R), b ≠ 0 ∧ Derive Φ B c d (fun _ => b)

inductive Run (Φ : Finset (Clause V)) (d : ℕ) : Finset (Block V) → Prop
  | nil : Run Φ d ∅
  | step {B : Finset (Block V)} {c : Block V} : Run Φ d B → Learn Φ d B c → Run Φ d (insert c B)

def Refutes (Φ : Finset (Clause V)) (d : ℕ) (B : Finset (Block V)) :=
  Run Φ d B ∧ bot V ∈ B

theorem sound (h : Refutes Φ d B) : ¬Satisfiable Φ := by
  rintro ⟨w,hw⟩
  suffices ∀ E, Run Φ d E → ∀ b ∈ E, ¬ b.hit w from this _ h.1 _ h.2 (by simp [Block.hit,bot])
  intro E run
  induction run with
  | nil => simp
  | @step E c _ l ih =>
    intro b hb bad
    rcases mem_insert.mp hb with rfl | he
    · obtain ⟨T,inst,r,nr,p⟩ := l
      apply nr
      suffices ∀ {K : Type} [CommRing K] {f : Word V → K}, Derive Φ E b d f → f w = 0 from this p
      intro K _ f t
      induction t with
      | @seed _ _ _ f a kn _ _ imp =>
        by_contra ne
        have v := imp w bad ne
        rcases kn with ⟨a,ha,rfl⟩ | he
        · exact hw _ ha v
        · exact ih _ he v
      | add _ _ x y => simp [x,y]
      | mul _ _ _ x => simp [x]
      | change _ _ _ _ imp x => exact imp w x
      | linear _ z _ _ x => simp [x,z]
    · exact ih b he bad

theorem weaken (a : Known Φ B c) {b : Block V} (h : ∀ w, b.hit w → c.hit w) : Learn Φ d B b :=
  ⟨ℤ,inferInstance,1,one_ne_zero,.seed (t := ∅) a (by simp) (fun _ _ _ => rfl)
    (fun w e _ => h w e)⟩

/-- The two clauses may each omit arbitrary literals of the context. -/
theorem resolve (hd : 1 ≤ d) (v : V) {a b : Block V} (ha : Known Φ B a) (hb : Known Φ B b)
    (e : ∀ w, c.hit w → w v = false → a.hit w)
    (u : ∀ w, c.hit w → w v = true → b.hit w) : Learn Φ d B c := by
  let f := fun w : Word V => if w v then (0 : ℤ) else 1
  let g := fun w : Word V => if w v then (1 : ℤ) else 0
  have le : ({v} : Finset V).card ≤ d := by simpa
  have p : Derive Φ B c d f := .seed ha le
    (fun x y h => by simp [f,h v (mem_singleton_self _)])
    (fun w h n => e w h (by cases q : w v <;> simp_all [f]))
  have q : Derive Φ B c d g := .seed hb le
    (fun x y h => by simp [g,h v (mem_singleton_self _)])
    (fun w h n => u w h (by cases q : w v <;> simp_all [g]))
  have eq : f+g = (fun _ => (1 : ℤ)) := by ext w; cases h : w v <;> simp [f,g,h]
  exact ⟨ℤ,inferInstance,1,one_ne_zero,eq ▸ p.add q⟩

theorem complete [Fintype V] (hd : 1 ≤ d) (h : ¬Satisfiable Φ) :
    ∃ B, Refutes Φ d B := by
  have build (t : Finset V) (c : Block V) (cov : ∀ i, i ∈ c.vars ∨ i ∈ t)
      (B : Finset (Block V)) (run : Run Φ d B) : ∃ E, Run Φ d E ∧ B ⊆ E ∧ c ∈ E := by
    induction t using Finset.induction_on generalizing c B with
    | empty =>
      obtain ⟨a,ha,hit⟩ : ∃ a ∈ Φ, a.fails c.pat := by
        by_contra! no
        exact h ⟨_,no⟩
      have l : Learn Φ d B c := by
        apply weaken (c := input a) (.inl ⟨a,ha,rfl⟩)
        intro w hw i hi
        exact (hw i (by simpa using cov i)).trans (hit i hi)
      exact ⟨_,run.step l,subset_insert ..,mem_insert_self ..⟩
    | @insert i t _ ih =>
      by_cases hmem : i ∈ c.vars
      · apply ih c _ B run
        intro j
        specialize cov j
        simp only [mem_insert] at cov
        grind
      let child := fun a : Bool => Block.mk (insert i c.vars) (fixAt i a c.pat)
      have cover (a) (j) : j ∈ (child a).vars ∨ j ∈ t := by
        specialize cov j
        simp only [child,mem_insert] at cov ⊢
        grind
      obtain ⟨E,re,be,ce⟩ := ih _ (cover false) B run
      obtain ⟨F,rf,ef,cf⟩ := ih _ (cover true) E re
      have hit (a) (w) (hw : c.hit w) (ei : w i = a) : (child a).hit w := by
        intro j hj
        rcases mem_insert.mp hj with rfl | m
        · simpa [child,fixAt] using ei
        · simpa [child,fixAt,show j ≠ i from fun e => hmem (e ▸ m)] using hw j m
      have l := resolve (c := c) (Φ := Φ) hd i (.inr (ef ce)) (.inr cf) (hit false) (hit true)
      exact ⟨_,rf.step l,(be.trans ef).trans (subset_insert ..),mem_insert_self ..⟩
  obtain ⟨E,r,_,q⟩ := build univ (bot V) (by simp) ∅ .nil
  exact ⟨E,r,q⟩

end
end PlatosKey.Reuse
