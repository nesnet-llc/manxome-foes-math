module

public import PlatosKey.Unique.Bank
public import PlatosKey.Unique.Code

@[expose] public section
namespace PlatosKey.Unique
open Finset Reuse
open scoped Classical
noncomputable section

/-! Nonzero kernel vectors obtained from one common functional. The row
index need not be finite. Each equation may use different learned blocks. -/
variable {P H V K I J : Type} [Field K] [Fintype I]
  {d r D : ℕ}

def Accepts (B : Word P → J → I → K) (z : Word P) :=
  ∃ v : I → K, v ≠ 0 ∧ ∀ j, ∑ i, B z j i * v i = 0

def Signal (Φ : Finset (Clause V)) (sel : P → V) (plant : Word V)
    (d : ℕ) (B : Word P → J → I → K) (f : I → Word V → K) :=
  (∀ i, Low d (f i)) ∧ (∃ i, f i plant ≠ 0) ∧
  ∀ j, Proves Φ d (fun w => ∑ i, B (w ∘ sel) j i * f i w)

variable [Fintype P] [Fintype H] {G : Graph P H}

theorem integrate (μ : (Choice P H → K) →ₗ[K] K)
    (u : Word P → Choice P H → K) (lo : ∀ x, Low D (fun z => u z x)) :
    Low D (fun z => μ (u z)) := by
  let e := fun (x y : Choice P H) => if y = x then (1 : K) else 0
  have eq : (fun z => μ (u z)) = ∑ x, (fun z => u z x * μ (e x)) := by
    funext z
    have h : u z = ∑ x, u z x • e x := by
      ext y
      simp [sum_apply,e]
    conv => lhs; rw [h,map_sum]
    simp only [map_smul,smul_eq_mul,sum_apply]
  rw [eq]
  have one (x) : Low D (fun z => u z x * μ (e x)) := by
    have a : Low 0 (fun _ : Word P => μ (e x)) :=
      .one (s := ∅) (fun _ _ _ => rfl) (by simp)
    exact times (lo x) a
  generalize (univ : Finset (Choice P H)) = t
  induction t using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert x s h ih => rw [sum_insert h]; exact (one x).plus ih

theorem kernels [Nonempty P] {Φ : Finset (Clause V)} {sel : P → V} {plant : Word V}
    {B : Word P → J → I → K} {f : I → Word V → K}
    {C : Finset (Word P)} (closed : AdditiveSet C)
    (E : Word P → Choice P H → Word V)
    (a : Sparse G) (b : Expands G (r+r))
    (cap : 18*d ≤ r) (m : ∀ z, LocalMap (E z) 6)
    (n : ∀ x, LocalMap (fun z => E z x) 48)
    (ax : ∀ z ∈ C, ∀ q ∈ Φ, Holds G r (E z) (input q))
    (read : ∀ z x, E z x ∘ sel = z)
    (start : ∀ x, E (fun _ => false) x = plant)
    (size : 48*d ≤ D) (room : D ≤ Fintype.card P)
    (cert : Signal Φ sel plant d B f) :
    C.card ≤ ((Fintype.card P).choose D * 2^D) * (univ.filter (Accepts B)).card := by
  obtain ⟨lo,⟨i,hi⟩,rows⟩ := cert
  obtain ⟨μ,unit,kill⟩ := functional (K := K) a b
  let v (z) (k) := μ (fun x => f k (E z x))
  have live : v (fun _ => false) i ≠ 0 := by
    have eq : (fun x => f i (E (fun _ => false) x)) =
        f i plant • (fun _ : Choice P H => (1 : K)) := by ext x; simp [start]
    unfold v
    rw [eq,map_smul,smul_eq_mul]
    exact mul_ne_zero hi unit
  have small : Low D (fun z => v z i) := by
    refine integrate μ (fun z x => f i (E z x)) ?_
    intro x
    exact ((n x).low (lo i)).map (fun _ _ h t => .one h (t.trans size))
  apply (covering closed live room small).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro z hz
  obtain ⟨hz,ne⟩ := mem_filter.mp hz
  refine mem_filter.mpr ⟨mem_univ _,v z,fun e => ne (congrFun e i),fun j => ?_⟩
  have h := kill _ (certified a b cap (m z) (ax z hz) (rows j))
  have eq : (fun w => ∑ k, B (w ∘ sel) j k * f k w) ∘ E z =
      ∑ k, B z j k • (fun x => f k (E z x)) := by
    ext x
    simp [sum_apply,read]
  rw [eq,map_sum] at h
  simpa only [map_smul,smul_eq_mul] using h

end
end PlatosKey.Unique
