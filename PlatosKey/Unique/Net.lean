module

public import PlatosKey.Unique.Gate

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Physical bits and a two-parameter substitution. Labels on the holes
are only used in the proof and never occur as free variables of the CNF. -/
namespace Net
variable {P Q H : Type} [Fintype P] [Fintype Q] [Fintype H]
  (A : Graph P Q) (G : Graph P H)

abbrev Pack {X Y : Type} (D : Graph X Y) := Σ i, Finset ↥(D i)
abbrev V := P ⊕ (Σ i, ↥(G i)) ⊕ Pack G ⊕ Pack (rows A)

def bit (i : P) : V A G := .inl i
def edge (i : P) (j : ↥(G i)) : V A G := .inr (.inl ⟨i,j⟩)
def out (i : P) (s : Finset ↥(G i)) : V A G := .inr (.inr (.inl ⟨i,s⟩))
def par (q : Q) (s : Finset ↥(rows A q)) : V A G := .inr (.inr (.inr ⟨q,s⟩))
def checkIn (q : Q) (i : ↥(rows A q)) := bit A G i.val
def fromHole (h : H) (i : ↥(rows G h)) :=
  edge A G i.val ⟨h,(mem_filter.mp i.property).2⟩

def active (z : Word P) (x : Choice P H) (i : P) (j : ↥(G i)) :=
  z i && decide (x j.val = i)

def view (z : Word P) (x : Choice P H) : Word (V A G)
  | .inl i => z i
  | .inr (.inl ⟨i,h⟩) => active G z x i h
  | .inr (.inr (.inl ⟨i,s⟩)) => anyBit (active G z x i) s
  | .inr (.inr (.inr ⟨q,s⟩)) => oddBit (fun i : ↥(rows A q) => z i.val) s

def raw (w : Word (V A G)) := w ∘ bit A G

def Tests (w : Word (V A G)) :=
  ((∀ i s, w (out A G i s) = anyBit (w ∘ edge A G i) s) ∧
   (∀ i, w (out A G i univ) = w (bit A G i))) ∧
  ((∀ q s, w (par A G q s) = oddBit (w ∘ checkIn A G q) s) ∧
   (∀ q, w (par A G q univ) = false)) ∧
  (∀ h i j, w (fromHole A G h i) = true → w (fromHole A G h j) = true → i.val = j.val)

omit [Fintype H] [Fintype Q] in
theorem read (z : Word P) (x : Choice P H) : raw A G (view A G z x) = z := rfl

omit [Fintype H] [Fintype Q] in
theorem blank (x : Choice P H) : view A G (fun _ => false) x = fun _ => false := by
  funext v
  rcases v with i | ⟨i,h⟩ | ⟨i,s⟩ | ⟨q,s⟩ <;>
    simp [view,anyBit,active,oddBit,digit,show unpack 0 = false by decide]

omit [Fintype H] [Fintype Q] in
theorem inLabels (a : Sparse G) (z : Word P) : LocalMap (view A G z) 6 := by
  rintro (i | ⟨i,h⟩ | ⟨i,s⟩ | ⟨q,s⟩)
  · exact ⟨∅,by simp,fun _ _ _ => rfl⟩
  · exact ⟨G i,a i,fun x y e => by simp [view,active,e _ h.property]⟩
  · refine ⟨G i,a i,fun x y e => ?_⟩
    have eq : active G z x i = active G z y i := by
      funext j
      simp [active,e _ j.property]
    exact congrArg (fun u => anyBit u s) eq
  · exact ⟨∅,by simp,fun _ _ _ => rfl⟩

omit [Fintype H] [Fintype Q] in
theorem inShared (a : Thin A 48) (x : Choice P H) :
    LocalMap (fun z => view A G z x) 48 := by
  rintro (i | ⟨i,h⟩ | ⟨i,s⟩ | ⟨q,s⟩)
  · exact ⟨{i},by simp,fun _ _ e => e i (mem_singleton_self _)⟩
  · exact ⟨{i},by simp,fun z w e => by simp [view,active,e _ (mem_singleton_self _)]⟩
  · refine ⟨{i},by simp,fun z w e => ?_⟩
    have eq : active G z x i = active G w x i := by
      funext j
      simp [active,e i (mem_singleton_self _)]
    exact congrArg (fun u => anyBit u s) eq
  · refine ⟨rows A q,a q,fun z w e => ?_⟩
    exact congrArg (fun u => oddBit u s) (funext fun i : ↥(rows A q) => e i.val i.property)

omit [Fintype H] [Fintype Q] in
theorem total (w : Word (V A G)) (q : Q) :
    oddBit (w ∘ checkIn A G q) univ = unpack (syndrome A (raw A G w) q) := by
  unfold oddBit syndrome
  exact congrArg unpack (sum_attach (rows A q) (fun i => digit (raw A G w i)))

end Net

end
end PlatosKey.Unique
