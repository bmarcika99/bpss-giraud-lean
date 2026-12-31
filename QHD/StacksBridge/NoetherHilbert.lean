import QHD.StacksBridge.NoetherDifferences
import QHD.StacksBridge.NoetherRees
import Mathlib.LinearAlgebra.Dimension.RankNullity

/-! # A uniform Hilbert polynomial bound in one of two degrees

For multiplication by one vertical generator, take the kernel and
cokernel on a homogeneous subquotient. Both are annihilated by that
generator. Their difference gives the first difference of the original
Hilbert function. The base case uses the ascending chain of cutoffs.
-/

noncomputable section

open Module Submodule LinearMap

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]

theorem finite_smaller {U V : Submodule K R} [Module.Finite K V] (h : U ≤ V) :
    Module.Finite K U :=
  Module.Finite.of_injective (Submodule.inclusion h) (Submodule.inclusion_injective h)

theorem rank_map (L : R →ₗ[K] R) (U : Submodule K R) [Module.Finite K U] :
    finrank K (U.map L) + finrank K (U ⊓ L.ker : Submodule K R) = finrank K U := by
  letI : Module.Finite K (U ⊓ L.ker : Submodule K R) :=
    finite_smaller (inf_le_left : U ⊓ L.ker ≤ U)
  have e := L.rank_map_add_rank_inf_ker U
  rw [← Module.finrank_eq_rank K (U.map L),
    ← Module.finrank_eq_rank K (U ⊓ L.ker : Submodule K R), ← Module.finrank_eq_rank K U] at e
  exact_mod_cast e

theorem rank_step (L : R →ₗ[K] R) (U V : Submodule K R)
    [Module.Finite K U] [Module.Finite K V] :
    finrank K (V ⊔ U.map L : Submodule K R) +
      finrank K (U ⊓ V.comap L : Submodule K R) = finrank K V + finrank K U := by
  letI : Module.Finite K (U ⊓ V.comap L : Submodule K R) :=
    finite_smaller (inf_le_left : U ⊓ V.comap L ≤ U)
  have e := rank_map L U
  have t := rank_map L (U ⊓ V.comap L)
  have w := Submodule.finrank_sup_add_finrank_inf_eq V (U.map L)
  have h : L.ker ≤ V.comap L := by
    intro x hx
    change L x ∈ V
    rw [LinearMap.mem_ker.mp hx]
    exact V.zero_mem
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_eq_right.mpr h,
    inf_comm (U.map L) V] at t
  omega

def lower (x : R) (C D : Grid K R) : Grid K R :=
  fun p q => C p q ⊓ (D p (q + 1)).comap (LinearMap.mulLeft K x)

def upper (x : R) (C D : Grid K R) : Grid K R
  | p, 0 => D p 0
  | p, q + 1 => D p (q + 1) ⊔ (C p q).map (LinearMap.mulLeft K x)

variable {a b s : Finset R} {C D : Grid K R} {x : R}

theorem lower_mem {p q : ℕ} {z : R} :
    z ∈ lower x C D p q ↔ z ∈ C p q ∧ x * z ∈ D p (q + 1) := Iff.rfl

theorem upper_mem {p q : ℕ} {z : R} :
    z ∈ upper x C D p (q + 1) ↔
      ∃ u ∈ D p (q + 1), ∃ v ∈ C p q, u + x * v = z := by
  rw [upper, Submodule.mem_sup]
  constructor
  · rintro ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u, hu, v, hv, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, _, ⟨v, hv, rfl⟩, rfl⟩

theorem lower_stable (x : R) (hc : Stable a b C) (hd : Stable a b D) :
    Stable a b (lower x C D) := by
  constructor
  · intro y hy p q z hz
    obtain ⟨h, k⟩ := lower_mem.mp hz
    apply lower_mem.mpr
    refine ⟨hc.1 y hy p q z h, ?_⟩
    rw [mul_left_comm]
    exact hd.1 y hy p (q + 1) _ k
  · intro y hy p q z hz
    obtain ⟨h, k⟩ := lower_mem.mp hz
    apply lower_mem.mpr
    refine ⟨hc.2 y hy p q z h, ?_⟩
    rw [mul_left_comm]
    exact hd.2 y hy p (q + 1) _ k

theorem le_upper (x : R) (C D : Grid K R) : D ≤ upper x C D := by
  intro p q
  cases q with
  | zero => exact le_refl (D p 0)
  | succ q => rw [upper]; exact le_sup_left

theorem upper_stable (x : R) (hc : Stable a b C) (hd : Stable a b D) :
    Stable a b (upper x C D) := by
  constructor
  · intro y hy p q z hz
    cases q with
    | zero =>
      rw [upper] at hz ⊢
      exact hd.1 y hy p 0 z hz
    | succ q =>
      obtain ⟨u, hu, v, hv, rfl⟩ := upper_mem.mp hz
      exact upper_mem.mpr ⟨_, hd.1 y hy p _ _ hu, _, hc.1 y hy p _ _ hv,
        by rw [mul_add, mul_left_comm x y v]⟩
  · intro y hy p q z hz
    cases q with
    | zero =>
      rw [upper] at hz
      exact le_upper x C D p 1 (hd.2 y hy p 0 z hz)
    | succ q =>
      obtain ⟨u, hu, v, hv, rfl⟩ := upper_mem.mp hz
      exact upper_mem.mpr ⟨_, hd.2 y hy p _ _ hu, _, hc.2 y hy p _ _ hv,
        by rw [mul_add, mul_left_comm x y v]⟩

theorem upper_le (hx : x ∈ b) (hc : Stable a b C) (hD : D ≤ C) :
    upper x C D ≤ C := by
  intro p q z hz
  cases q with
  | zero =>
    rw [upper] at hz
    exact hD p 0 hz
  | succ q =>
    obtain ⟨u, hu, v, hv, rfl⟩ := upper_mem.mp hz
    exact (C p (q + 1)).add_mem (hD p _ hu) (hc.2 x hx p q _ hv)

theorem kills_lower [DecidableEq R] (hk : Kills b (insert x s) C D) :
    Kills b s (lower x C D) D := by
  intro y hy hs p q z hz
  obtain ⟨h, k⟩ := lower_mem.mp hz
  by_cases e : y = x
  · subst y
    exact k
  · exact hk y hy (by simp [e, hs]) p q z h

theorem kills_upper [DecidableEq R] (hk : Kills b (insert x s) C D) :
    Kills b s C (upper x C D) := by
  intro y hy hs p q z hz
  by_cases e : y = x
  · subst y
    exact upper_mem.mpr ⟨0, (D p (q + 1)).zero_mem, z, hz, zero_add _⟩
  · exact le_upper x C D p _ (hk y hy (by simp [e, hs]) p q z hz)

def ranks (C D : Grid K R) (p q : ℕ) : ℤ :=
  (finrank K (C p q) : ℤ) - finrank K (D p q)

theorem ranks_step (x : R) (hC : C ≤ blocks K a b) (hD : D ≤ C) (p q : ℕ) :
    ranks C D p (q + 1) - ranks C D p q =
      ranks C (upper x C D) p (q + 1) - ranks (lower x C D) D p q := by
  have hf (i j : ℕ) : Module.Finite K (C i j) := by
    letI := blocks_finite (K := K) a b i j
    exact finite_smaller (hC i j)
  letI := hf p q
  letI := hf p (q + 1)
  letI := finite_smaller (hD p (q + 1))
  have e : finrank K (upper x C D p (q + 1)) + finrank K (lower x C D p q) =
      finrank K (D p (q + 1)) + finrank K (C p q) :=
    rank_step (LinearMap.mulLeft K x) (C p q) (D p (q + 1))
  -- Do the integer arithmetic before specializing to the submodule ranks.
  have arith (a b c d u v : ℕ) (h : u + v = b + c) :
      (a : ℤ) - b - ((c : ℤ) - d) = (a : ℤ) - u - ((v : ℤ) - d) := by
    omega
  exact arith (finrank K (C p (q + 1))) (finrank K (D p (q + 1)))
    (finrank K (C p q)) (finrank K (D p q))
    (finrank K (upper x C D p (q + 1))) (finrank K (lower x C D p q)) e

theorem ranks_bound (s : Finset R) (hs : s ⊆ b) (hc : Stable a b C) (hd : Stable a b D)
    (hC : C ≤ blocks K a b) (hD : D ≤ C) (hk : Kills b s C D) :
    ∃ N, ∀ p q, N ≤ q → diff s.card (ranks C D p) q = 0 := by
  classical
  induction s using Finset.induction_on generalizing C D with
  | empty =>
    obtain ⟨N, hN⟩ := vertical_bound hc hd hk hC hD
    refine ⟨N, fun p q hq => ?_⟩
    rw [Finset.card_empty, diff, ranks, hN p q hq, sub_self]
  | @insert x s hx ih =>
    have hxb := hs (Finset.mem_insert_self x s)
    have hsb := (Finset.subset_insert x s).trans hs
    have hu := upper_le hxb hc hD
    have hl : lower x C D ≤ C := fun _ _ => inf_le_left
    have hdl : D ≤ lower x C D := fun p q z hz =>
      lower_mem.mpr ⟨hD p q hz, hd.2 x hxb p q z hz⟩
    obtain ⟨U, hU⟩ := ih (C := C) (D := upper x C D) hsb hc
      (upper_stable x hc hd) hC hu (kills_upper hk)
    obtain ⟨V, hV⟩ := ih (C := lower x C D) (D := D) hsb
      (lower_stable x hc hd) hd (hl.trans hC) hdl (kills_lower hk)
    refine ⟨max U V, fun p q hq => ?_⟩
    have e : (fun j => ranks C D p (j + 1) - ranks C D p j) =
        fun j => ranks C (upper x C D) p (j + 1) - ranks (lower x C D) D p j :=
      funext (ranks_step x hC hD p)
    have w := congrArg (fun g => diff s.card g q) e
    simp only [diff_sub, diff_shift] at w
    rw [Finset.card_insert_of_notMem hx, diff, w, hU p (q + 1) (by omega),
      hV p q (by omega), sub_zero]

def hilbert (K : Type*) [Field K] [Algebra K R] (a b : Finset R) (p q : ℕ) : ℤ :=
  finrank K (blocks K a b p q)

/-- The order can be chosen to be the number of vertical generators. -/
theorem hilbert_bound (K : Type*) [Field K] [Algebra K R] (a b : Finset R) :
    ∃ N, ∀ p q, N ≤ q → diff b.card (hilbert K a b p) q = 0 := by
  have hd : Stable a b (⊥ : Grid K R) := by
    constructor <;> intro x hx p q z hz
    all_goals
      change z ∈ (⊥ : Submodule K R) at hz
      have hz0 : z = 0 := by simpa using hz
      rw [hz0, mul_zero] <;> exact Submodule.zero_mem _
  have hk : Kills b b (blocks K a b) ⊥ := fun _ h h' => (h' h).elim
  have e : ranks (blocks K a b) ⊥ = hilbert K a b := by
    funext p q
    change (finrank K (blocks K a b p q) : ℤ) - finrank K (⊥ : Submodule K R) =
      (finrank K (blocks K a b p q) : ℤ)
    rw [finrank_bot, Nat.cast_zero, sub_zero]
  rw [← e]
  exact ranks_bound b (Finset.Subset.refl _) (blocks_stable a b) hd le_rfl bot_le hk

end QHD.StacksBridge.Noether
