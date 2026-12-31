import QHD.StacksBridge.ProjectiveSyzygies

/-! # Clearing powers of the homogeneous coordinates

A section of degree n on D₊(x) is written in the ambient ring, with
a power of x as denominator. The ambient ring can be a function
field, or a tensor product of function fields. It need not be a domain.
-/

noncomputable section

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {R : Type*} [CommRing R] {b : Finset R}

section Powers

variable {V : Type*} [MulAction R V]

def Steps (b : Finset R) (P : ℕ → V → Prop) : Prop :=
  ∀ x ∈ b, ∀ n z, P n z → P (n + 1) (x • z)

theorem power_step {P : ℕ → V → Prop} (hp : Steps b P)
    {x : R} (hx : x ∈ b) {n : ℕ} {z : V} (hz : P n z) (k : ℕ) :
    P (n + k) (x ^ k • z) := by
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    rw [pow_succ', mul_smul]
    exact hp x hx _ _ ih

/-- Descend from powers of each generator separately. No bound on the
denominators enters the final degree threshold. -/
theorem power_descent {P Q : ℕ → V → Prop} (hp : Steps b P) (hq : Steps b Q) {N : ℕ}
    (detect : ∀ n, N ≤ n → ∀ z, P n z → (∀ x ∈ b, Q (n + 1) (x • z)) → Q n z)
    (s : Finset R) (hs : s ⊆ b) (n : ℕ) (hn : N ≤ n) (z : V) (hz : P n z)
    (localize : ∀ x ∈ s, ∃ k : ℕ, Q (n + k) (x ^ k • z))
    (rest : ∀ x ∈ b, x ∉ s → Q (n + 1) (x • z)) : Q n z := by
  classical
  induction s using Finset.induction_on generalizing n z with
  | empty => exact detect n hn z hz (fun x hx => rest x hx (Finset.notMem_empty _))
  | @insert x s hx ih =>
    have hxb := hs (Finset.mem_insert_self x s)
    obtain ⟨k, hk⟩ := localize x (Finset.mem_insert_self x s)
    have down (m : ℕ) (h : Q (n + (m + 1)) (x ^ (m + 1) • z)) :
        Q (n + m) (x ^ m • z) := by
      refine ih (n := n + m) (z := x ^ m • z) ((Finset.subset_insert x s).trans hs)
        (by omega) (power_step hp hxb hz m) ?_ ?_
      · intro y hy
        obtain ⟨j, hj⟩ := localize y ((Finset.subset_insert x s) hy)
        refine ⟨j, ?_⟩
        rw [← mul_smul, mul_comm, mul_smul, show n + m + j = n + j + m by omega]
        exact power_step hq hxb hj m
      · intro y hy hy'
        by_cases e : y = x
        · subst y
          rw [pow_succ', mul_smul] at h
          exact h
        rw [← mul_smul, mul_comm, mul_smul, show n + m + 1 = n + 1 + m by omega]
        exact power_step hq hxb (rest y hy (by simp [e, hy'])) m
    induction k with
    | zero => simpa using hk
    | succ k ihk => exact ihk (down k hk)

end Powers

variable {K : Type*} [Field K] [Algebra K R] {a : Finset R} {C D : Grid K R}
  {p n : ℕ} {x y z w : R}

def OnChart (C : Grid K R) (p n : ℕ) (x z : R) : Prop :=
  ∃ k : ℕ, x ^ k * z ∈ C p (n + k)

def OnOverlap (D : Grid K R) (p n : ℕ) (x y z : R) : Prop :=
  ∃ k : ℕ, (x * y) ^ k * z ∈ D p (n + k + k)

theorem chart_of_mem (x : R) (hz : z ∈ C p n) : OnChart C p n x z :=
  ⟨0, by simpa using hz⟩

theorem grid_steps (hc : Stable a b C) (p : ℕ) :
    Steps b (fun n (z : R) => z ∈ C p n) :=
  fun x hx n z hz => hc.2 x hx p n z hz

theorem raise_fraction (hc : Stable a b C) (hx : x ∈ b) {j k : ℕ} (hj : j ≤ k)
    (hz : x ^ j * z ∈ C p (n + j)) : x ^ k * z ∈ C p (n + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [pow_add, mul_comm (x ^ j), mul_assoc, ← Nat.add_assoc]
  exact power_step (grid_steps hc p) hx hz m

theorem chart_sub (hc : Stable a b C) (hx : x ∈ b)
    (hz : OnChart C p n x z) (hw : OnChart C p n x w) : OnChart C p n x (z - w) := by
  obtain ⟨i, hi⟩ := hz
  obtain ⟨j, hj⟩ := hw
  refine ⟨max i j, ?_⟩
  rw [mul_sub]
  exact (C p _).sub_mem (raise_fraction hc hx (le_max_left i j) hi)
    (raise_fraction hc hx (le_max_right i j) hj)

theorem chart_step (hc : Stable a b C) (hy : y ∈ b) (hz : OnChart C p n x z) :
    OnChart C p (n + 1) x (y * z) := by
  obtain ⟨k, hk⟩ := hz
  refine ⟨k, ?_⟩
  rw [mul_left_comm, show n + 1 + k = n + k + 1 by omega]
  exact hc.2 y hy p _ _ hk

theorem chart_cancel (hz : OnChart C p (n + 1) x (x * z)) : OnChart C p n x z := by
  obtain ⟨k, hk⟩ := hz
  exact ⟨k + 1, by rw [pow_succ, mul_assoc, show n + (k + 1) = n + 1 + k by omega]; exact hk⟩

theorem chart_bound (hc : Stable a b C) (hd : Stable a b D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) :
    ∃ N, ∀ p n, N ≤ n → ∀ z ∈ C p n, (∀ x ∈ b, OnChart D p n x z) → z ∈ D p n := by
  obtain ⟨N, hN⟩ := socle_bound hc hd hC hD
  refine ⟨N, fun p n hn z hz hv => ?_⟩
  exact power_descent (grid_steps hc p) (grid_steps hd p) (hN p)
    b (Finset.Subset.refl _) n hn z hz hv (fun _ hx h => (h hx).elim)

end QHD.StacksBridge.Noether
