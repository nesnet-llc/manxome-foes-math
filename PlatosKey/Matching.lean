module

public import PlatosKey.Draw

@[expose] public section

namespace PlatosKey
open Finset

/-! # The exceptional characteristic

A free row or column currently sums to zero. Every other one sums to one.
A draw adds one at a free intersection, retiring both endpoints.
-/
namespace Draw
variable {I J R K : Type} [DecidableEq I] [DecidableEq J] [CommRing R] [Field K]

def Live (K : Type) [Field K] (s : State I J R) (d : ℕ) :=
  ∀ k < d, (↑(s.left.card - k) : K) ≠ 0 ∧
    (↑(s.left.card - k) : K) = ↑(s.right.card - k)

def Fixed (s : State I J R) (t : Stars I J) :=
  (∀ i, Sum.inl i ∈ t → i ∉ s.left) ∧ (∀ j, Sum.inr j ∈ t → j ∉ s.right)

def Ready [Fintype I] [Fintype J] (s : State I J R) :=
  (∀ i, row s.data i = if i ∈ s.left then 0 else 1) ∧
  (∀ j, col s.data j = if j ∈ s.right then 0 else 1)

omit [DecidableEq I] [DecidableEq J] [CommRing R] in
lemma fixed_mono {s : State I J R} {u t} (h : Fixed s u) (ht : t ⊆ u) : Fixed s t :=
  ⟨fun i hi => h.1 i (ht hi), fun j hj => h.2 j (ht hj)⟩

lemma fixed_hit {s : State I J R} {i j} {u} (h : Fixed s u)
    (hi : i ∈ s.left) (hj : j ∈ s.right) :
    Fixed (hit s i j) u ∧ Seen u (hit s i j).data s.data := by
  refine ⟨⟨fun a ha he => h.1 a ha (mem_of_mem_erase he),
    fun b hb he => h.2 b hb (mem_of_mem_erase he)⟩, ?_⟩
  intro a b hab
  rcases hab with ha|hb
  · have : a ≠ i := by rintro rfl; exact h.1 _ ha hi
    simp [hit, spike, dotAt, this]
  · have : b ≠ j := by rintro rfl; exact h.2 _ hb hj
    simp [hit, spike, dotAt, this]

omit [DecidableEq I] [DecidableEq J] [CommRing R] in
lemma live_less {s : State I J R} {d} (h : Live K s (d+1)) : Live K s d :=
  fun k hk => h k (by omega)

lemma live_hit {s : State I J R} {i j d} (h : Live K s (d+1))
    (hi : i ∈ s.left) (hj : j ∈ s.right) : Live K (hit s i j) d := by
  intro k hk
  simpa only [hit, card_erase_of_mem hi, card_erase_of_mem hj, Nat.sub_sub,
    Nat.add_comm 1 k] using h (k+1) (by omega)

variable [Fintype I] [Fintype J]

lemma ready_hit {s : State I J R} {i j} (h : Ready s)
    (hi : i ∈ s.left) (hj : j ∈ s.right) : Ready (hit s i j) := by
  constructor
  · intro a
    by_cases e : a = i <;> simp [hit, h.1, dotAt, e, hi]
  · intro b
    by_cases e : b = j <;> simp [hit, h.2, dotAt, e, hj]

/-- Evaluate an observable constant on all possible terminal states.
The unused budget allows a second run after the first. -/
theorem terminal (xs : List (I ⊕ J)) (t : Stars I J) (s : State I J R) (d : ℕ)
    (live : Live K s (xs.length + d)) (ready : Ready s) (fix : Fixed s t)
    (f : Test I J R K) (c : K)
    (endpt : ∀ z, Live K z d → Ready z → Fixed z (t ∪ xs.toFinset) →
      Seen t z.data s.data → f z = c) : run xs f s = c := by
  induction xs generalizing t s with
  | nil =>
    simp only [List.length_nil, zero_add] at live
    exact endpt s live ready (by simpa using fix) (fun _ _ _ => rfl)
  | cons a xs ih =>
    rw [List.length_cons, Nat.succ_add] at live
    obtain ⟨hn, he⟩ := live 0 (Nat.zero_lt_succ _)
    simp only [Nat.sub_zero] at hn he
    have next (z : State I J R) (lz : Live K z (xs.length+d)) (rz : Ready z)
        (fz : Fixed z (insert a t)) (ez : Seen t z.data s.data) : run xs f z = c := by
      apply ih _ _ lz rz fz
      intro w lw rw' fw ew
      apply endpt w lw rw'
      · simpa [List.toFinset_cons, union_insert, insert_union] using fw
      · intro i j h
        exact (ew.mono (subset_insert a t) i j h).trans (ez i j h)
    have old (h : Fixed s (insert a t)) : run xs f s = c :=
      next s (live_less live) ready h (fun _ _ _ => rfl)
    have takePair (i j) (hi : i ∈ s.left) (hj : j ∈ s.right)
        (ea : a = Sum.inl i ∨ a = Sum.inr j) : run xs f (hit s i j) = c := by
      obtain ⟨fz, ez⟩ := fixed_hit fix hi hj
      apply next _ (live_hit live hi hj) (ready_hit ready hi hj) _ ez
      rcases ea with rfl|rfl <;> constructor
      all_goals
        intro k hk
        rcases mem_insert.mp hk with hk|hk
        · cases hk
          all_goals simp [hit]
        · first | exact fz.1 _ hk | exact fz.2 _ hk
    cases a with
    | inl i =>
      change L i (run xs f) s = c
      by_cases h : i ∈ s.left
      · rw [L, ite_eq_left h, sum_congr rfl (fun j hj => takePair i j h hj (.inl rfl)),
          sum_const, nsmul_eq_mul, ← he, mul_comm, mul_div_cancel_right₀ _ hn]
      · rw [L, ite_eq_right h]
        apply old
        simpa [Fixed, h] using fix
    | inr j =>
      change C j (run xs f) s = c
      by_cases h : j ∈ s.right
      · rw [C, ite_eq_left h, sum_congr rfl (fun i hi => takePair i j hi h (.inr rfl)),
          sum_const, nsmul_eq_mul, mul_comm, mul_div_cancel_right₀ _ hn]
      · rw [C, ite_eq_right h]
        apply old
        simpa [Fixed, h] using fix

theorem ofState (d : ℕ) (t : Stars I J) (x : Grid I J R) (s : State I J R)
    (live : Live K s d) (ready : Ready s) (fix : Fixed s t) (pin : Seen t s.data x) :
    Nonempty (Atlas K d t x) := by
  have safe (u : Stars I J) (hu : u.card ≤ d) : Live K s (u.toList.length + 0) := by
    simp only [length_toList, Nat.add_zero]
    exact fun k hk => live k (lt_of_lt_of_le hk hu)
  let read (f : Grid I J R → K) : Test I J R K := fun z => f z.data
  let m (u : Stars I J) : Mean (Grid I J R) K :=
    if h : u.card ≤ d then
      { eval := fun f => run u.toList (read f) s
        add := fun f g => congrFun (run_add u.toList (read f) (read g)) s
        const := fun c => terminal u.toList t s 0 (safe u h) ready fix _ c
          (fun _ _ _ _ _ => rfl) }
    else ⟨fun f => f x, fun _ _ => rfl, fun _ => rfl⟩
  refine ⟨⟨m, ?_, ?_⟩⟩
  · intro u hu v hv f hf
    have hvd := (card_le_card hv).trans hu
    simp only [m, dite_eq_left hu, dite_eq_left hvd]
    let w := u \ v
    have e : u.toList.Perm (v.toList ++ w.toList) := by
      apply List.perm_of_nodup_nodup_toFinset_eq (nodup_toList u)
      · rw [List.nodup_append]
        exact ⟨nodup_toList v, nodup_toList w, fun a ha b hb e =>
          (mem_sdiff.mp (mem_toList.mp hb)).2 (e ▸ mem_toList.mp ha)⟩
      · simp [w, union_sdiff_of_subset hv]
    rw [perm e]
    change (List.foldr step (read f) (v.toList ++ w.toList)) s = _
    rw [List.foldr_append]
    have lv : Live K s (v.toList.length + (w.toList.length + 0)) := by
      simpa only [List.length_append, e.length_eq, add_zero] using safe u hu
    have pair := terminal v.toList t s (w.toList.length + 0) lv ready fix
      (fun z => run w.toList (read f) z - read f z) 0
    have aux : ∀ xs (g h : Test I J R K),
        run xs (fun z => g z - h z) = fun z => run xs g z - run xs h z := by
      intro xs g h
      have eq := run_add xs (fun z => g z - h z) h
      simp only [sub_add_cancel] at eq
      funext z
      exact eq_sub_iff_add_eq.mpr (congrFun eq.symm z)
    have hz := pair (by
      intro z lz rz fz _
      apply sub_eq_zero.mpr
      have fixed : Fixed z v := fixed_mono fz (by simp)
      exact terminal w.toList v z 0 lz rz fixed _ _ (fun _ _ _ _ h => hf _ _ h))
    rw [aux, sub_eq_zero] at hz
    exact hz
  · intro u hu f c h
    simp only [m, dite_eq_left hu]
    apply terminal u.toList t s 0 (safe u hu) ready fix
    intro z _ rz fz ez
    have fixed : Fixed z u := fixed_mono fz (by simp)
    apply h
    · exact fun i j a => (ez i j a).trans (pin i j a)
    · exact ⟨fun i hi => by rw [rz.1, ite_eq_right (fixed.1 i hi)],
        fun j hj => by rw [rz.2, ite_eq_right (fixed.2 j hj)]⟩

/-- Padding the two pinned sets to equal size lets us set every free
margin to zero. This single deterministic shift works for every query. -/
theorem matchingAtlas {p d : ℕ} (s : Stars I J) (x : Grid I J R)
    (hx : Good s x) (hp : p.Prime) (hK : (p : K) = 0)
    (hi : Fintype.card I = Fintype.card J + p) (hj : Fintype.card J + 1 = p)
    (hs : s.card + d < Fintype.card J) : Nonempty (Atlas K d s x) := by
  have hil : s.card < Fintype.card I := by omega
  have hjl : s.card < Fintype.card J := by omega
  obtain ⟨a, ha⟩ := outsideRow s hil
  obtain ⟨b, hb⟩ := outsideCol s hjl
  obtain ⟨u, hu, _, cu⟩ := exists_subsuperset_card_eq (subset_univ s.toLeft)
    card_toLeft_le (by simpa using hil.le)
  obtain ⟨v, hv, _, cv⟩ := exists_subsuperset_card_eq (subset_univ s.toRight)
    card_toRight_le (by simpa using hjl.le)
  let r (i : I) : R := if i ∈ u then 1 else 0
  let c (j : J) : R := if j ∈ v then 1 else 0
  have balance : (∑ i, r i) = ∑ j, c j := by
    simp [r, c, cu, cv]
  obtain ⟨y, ey, ry, cy⟩ := prescribe s x a b ha hb r c balance
    (fun i h => by simp [hx.1 i h, r, hu (mem_toLeft.mpr h)])
    (fun j h => by simp [hx.2 j h, c, hv (mem_toRight.mpr h)])
  apply ofState d s x ⟨univ \ u, univ \ v, y⟩ _ _ _ ey
  · intro k hk
    have hleft : Fintype.card I - s.card - k = (Fintype.card J - s.card - k) + p := by omega
    simp only [card_sdiff_of_subset (subset_univ _), card_univ, cu, cv, hleft,
      Nat.cast_add, hK, add_zero, and_true]
    have co : Nat.Coprime p (Fintype.card J - s.card - k) :=
      hp.coprime_iff_not_dvd.mpr (fun h => by
        have := Nat.le_of_dvd (by omega : 0 < Fintype.card J - s.card - k) h
        omega)
    intro h
    have he := congrArg (fun n : ℤ => (n : K)) (Nat.gcd_eq_gcd_ab p (Fintype.card J - s.card - k))
    simp [co.gcd_eq_one, hK, h] at he
  · constructor
    · intro i
      by_cases h : i ∈ u <;> simp [ry, r, h]
    · intro j
      by_cases h : j ∈ v <;> simp [cy, c, h]
  · exact ⟨fun i h he => (mem_sdiff.mp he).2 (hu (mem_toLeft.mpr h)),
      fun j h he => (mem_sdiff.mp he).2 (hv (mem_toRight.mpr h))⟩

end Draw

end PlatosKey
