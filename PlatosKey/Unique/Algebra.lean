module

public import PlatosKey.Unique.Project
public import PlatosKey.Reuse.System

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Projection restores the degree budget after every multiplication.
A substitution reading a bounded number of coordinates preserves locality. -/
variable {P H V X Y K L : Type} [CommRing K] [CommRing L]
  {G : Graph P H} {r d n : ℕ} {f g : Choice P H → K}

def LocalMap (σ : (X → Y) → Word V) (n : ℕ) :=
  ∀ v, ∃ t : Finset X, t.card ≤ n ∧ ∀ x y : X → Y, (∀ i ∈ t, x i = y i) → σ x v = σ y v

theorem LocalMap.joint {σ : (X → Y) → Word V} (m : LocalMap σ n) (s : Finset V) :
    ∃ t : Finset X, t.card ≤ n*s.card ∧
      ∀ x y : X → Y, (∀ i ∈ t, x i = y i) → ∀ i ∈ s, σ x i = σ y i := by
  choose t ct ht using m
  refine ⟨s.biUnion t,card_biUnion_le.trans ?_,fun x y h i hi => ht i x y fun j hj =>
    h j (mem_biUnion.mpr ⟨i,hi,hj⟩)⟩
  exact (sum_le_sum (s := s) fun i _ => ct i).trans (by simp [Nat.mul_comm])

theorem LocalMap.low {σ : (X → Y) → Word V} {u : Word V → K}
    (m : LocalMap σ n) (h : Low d u) : Low (n*d) (u ∘ σ) := by
  unfold Low at *
  induction h with
  | zero => exact .zero
  | @one s v a hs =>
    obtain ⟨t,nt,rd⟩ := m.joint s
    exact .one (s := t) (fun x y e => a _ _ (rd x y e)) (nt.trans (Nat.mul_le_mul_left _ hs))
  | plus _ _ a b => exact a.plus b

theorem times {a b : ℕ} (x : Low a f) (y : Low b g) : Low (a+b) (f*g) := by
  unfold Low at *
  induction x with
  | zero => rw [show (0 : Choice P H → K)*g = 0 by ext; simp]; exact .zero
  | @one s u h m =>
    induction y with
    | zero => rw [show u*(0 : Choice P H → K) = 0 by ext; simp]; exact .zero
    | @one t v k l =>
      exact .one (s := s ∪ t) (fun x y e =>
        congrArg₂ (· * ·) ((h.up subset_union_left) x y e) ((k.up subset_union_right) x y e))
        ((card_union_le _ _).trans (Nat.add_le_add m l))
    | @plus v w _ _ p q =>
      rw [show u*(v+w) = u*v + u*w by ext; simp [mul_add]]
      exact p.plus q
  | @plus u v _ _ p q =>
    rw [show (u+v)*g = u*g + v*g by ext; simp [add_mul]]
    exact p.plus q

theorem Error.widen {a b : ℕ} (h : Error G r a f) (n : a ≤ b) : Error G r b f := by
  unfold Error at *
  induction h with
  | one m l v => exact .one m (l.map (fun _ _ e k => .one e (k.trans n))) v
  | add _ _ i j => exact .add i j

theorem Error.times {a b : ℕ} (x : Error G r a f) (y : Low b g) :
    Error G r (a+b) (f*g) := by
  unfold Error at *
  induction x with
  | one n q z => exact .one n (Unique.times q y) (fun x hx => by simp [z x hx])
  | @add u v _ _ p q =>
    rw [show (u+v)*g = u*g + v*g by ext; simp [add_mul]]
    exact p.add q

theorem Error.linear (x : Error G r d f) (a : K → L)
    (z : a 0 = 0) (add : ∀ u v, a (u+v) = a u + a v) : Error G r d (a ∘ f) := by
  have low (u : Choice P H → K) (l : Low d u) : Low d (a ∘ u) := by
    unfold Low at *
    induction l with
    | zero =>
      rw [show a ∘ (0 : Choice P H → K) = 0 by ext; simp [z]]
      exact .zero
    | one h m => exact .one (fun _ _ e => congrArg a (h _ _ e)) m
    | @plus u v _ _ i j =>
      rw [show a ∘ (u+v) = a ∘ u + a ∘ v by ext; simp [add]]
      exact i.plus j
  unfold Error at *
  induction x with
  | one n l v => exact .one n (low _ l) (fun x hx => by simp [v x hx,z])
  | @add u v _ _ i j =>
    rw [show a ∘ (u+v) = a ∘ u + a ∘ v by ext; simp [add]]
    exact i.add j

theorem Error.support [Fintype P] [Fintype H] (a : Sparse G)
    (b : Expands G (r+r)) (h : Error G r d f) (n : d ≤ r)
    {T : Finset H} (nt : T.card ≤ r) (loc : On T f) :
    ∃ S : Finset P, S.card ≤ r ∧ Vanish G S f := by
  obtain ⟨S,ns,_,big⟩ := closure a b nt
  exact ⟨S,ns,Error.localize a b (h.widen n) loc big⟩

theorem Error.constant [Fintype P] [Fintype H] [Nonempty P] (a : Sparse G)
    (b : Expands G (r+r)) {c : K} (h : Error G r r (fun _ => c)) : c = 0 := by
  have z : ∀ s : Finset P, s.card ≤ r → Closed G ∅ s → s ⊆ ∅ := by
    intro s l t
    have u := boundary a b (l.trans (Nat.le_add_right _ _)) t
    rw [card_empty] at u
    rw [card_eq_zero.mp (show s.card = 0 by omega)]
  exact Error.localize a b h (fun _ _ _ => rfl) z (fun _ => Classical.arbitrary P)
    (by simp [Covers])

end
end PlatosKey.Unique
