module

public import PlatosKey.Residue

@[expose] public section

namespace PlatosKey
open Finset

/-! # Sharing input bits between row and column adders

The ambient wire names below are a convenience for the existence proof.
A second pass restricts the formula to the actual clause support. -/

noncomputable section
open scoped Classical

namespace Compiler
abbrev Wire (I J R : Type) :=
  Fin 3 ⊕ {f : Grid I J R → Bool // ∃ a : I ⊕ J, Looks {a} f}

variable {I J R : Type} [Fintype I] [Fintype J] [CommRing R]

def decode (x : Grid I J R) : Word (Wire I J R)
  | .inl _ => false
  | .inr f => f.val x

def ok (a : I ⊕ J) (w : Word (Wire I J R)) :=
  ∃ x, Good {a} x ∧ w = decode x

def owner [Nonempty I] : Wire I J R → I ⊕ J
  | .inl _ => .inl (Classical.arbitrary I)
  | .inr f => f.property.choose

omit [Fintype I] [Fintype J] [CommRing R] in
theorem size : ∃ u : Finset (Wire I J R), 3 ≤ u.card := by
  let e : Fin 3 ↪ Wire I J R := ⟨Sum.inl, Sum.inl_injective⟩
  exact ⟨univ.map e, by simp⟩

def horizontal (i : I) : Panel (ok (I := I) (J := J) (R := R)) (J → R) where
  name := .inl i
  size := size
  wire f := .inr ⟨fun x => f (x i), Sum.inl i, by
    intro x y e
    exact congrArg f (funext (fun j => e i j (.inl (mem_singleton_self _))))⟩
  valid z := ∑ j, z j = 1
  sound := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨x i, h.1 i (mem_singleton_self _), fun _ => rfl⟩

def vertical (j : J) : Panel (ok (I := I) (J := J) (R := R)) (I → R) where
  name := .inr j
  size := size
  wire f := .inr ⟨fun x => f (fun i => x i j), Sum.inr j, by
    intro x y e
    exact congrArg f (funext (fun i => e i j (.inr (mem_singleton_self _))))⟩
  valid z := ∑ i, z i = 1
  sound := by
    rintro _ ⟨x, h, rfl⟩
    exact ⟨fun i => x i j, h.2 j (mem_singleton_self _), fun _ => rfl⟩

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- The same functional wire obtains the same name even when witnessed
through different stars. Hence the entry bits cancel on arbitrary words. -/
theorem shared (i : I) (j : J) (k : ℕ) (w : Word (Wire I J (ZMod M))) :
    (horizontal (J := J) (R := ZMod M) i).res k (fun z => z j) w =
      (vertical (I := I) (R := ZMod M) j).res k (fun z => z i) w := by
  have aux (n : ℕ) (f : ZMod M → ℕ) :
      (horizontal (J := J) (R := ZMod M) i).num (ZMod M) n (fun z => f (z j)) w =
      (vertical (I := I) (R := ZMod M) j).num (ZMod M) n (fun z => f (z i)) w := by
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [Panel.num, Panel.num]
      exact congrArg₂ (· + ·) rfl (congrArg (2 * ·) (ih (fun z => f z / 2)))
  exact aux k ZMod.val

def tables (n m k : ℕ) := m * (n * (17*k+4) + 2*k) + n * (m * (17*k+4) + 2*k)

theorem compile (k : ℕ) (bound : 2*M ≤ 2^k) :
    Cost (ok (I := I) (J := J) (R := ZMod M)) (tables (Fintype.card I) (Fintype.card J) k)
      (fun _ => (Fintype.card I : ZMod M) - Fintype.card J) := by
  let x (i : I) (j : J) (w : Word (Wire I J (ZMod M))) :=
    (horizontal (J := J) (R := ZMod M) i).res k (fun z => z j) w
  have h (i : I) : Cost ok (Fintype.card J * (17*k+4) + 2*k)
      (fun w => (∑ j, x i j w) - 1) :=
    (horizontal (J := J) (R := ZMod M) i).impose bound (fun j z => z j) (fun _ hz => hz)
  have v (j : J) : Cost ok (Fintype.card I * (17*k+4) + 2*k)
      (fun w => (∑ i, x i j w) - 1) := by
    have hv := (vertical (I := I) (R := ZMod M) j).impose bound (fun i z => z i)
      (fun _ hz => hz)
    apply hv.eq
    intro w
    simp only [x, shared]
  have left := Cost.sum univ _ (fun i _ => h i)
  have right := Cost.sum univ _ (fun j _ => v j)
  rw [card_univ] at left right
  apply (right.sub left).eq
  intro w
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sum_comm]
  ring

theorem encode [Nonempty I] {Φ : Finset (Clause (Wire I J R))}
    (legal : ∀ c ∈ Φ, ∃ a, ∀ w, ok a w → ¬c.fails w) :
    Nonempty (Encoding I J R (Wire I J R) Φ) := by
  refine ⟨⟨owner, decode, ?_, ?_⟩⟩
  · intro s x y e v hv
    cases v with
    | inl => rfl
    | inr f => exact f.property.choose_spec x y (e.mono (singleton_subset_iff.mpr hv))
  · intro c hc
    obtain ⟨a,h⟩ := legal c hc
    exact ⟨a, fun x hx => h _ ⟨x,hx,rfl⟩⟩

end Compiler
end

end PlatosKey
