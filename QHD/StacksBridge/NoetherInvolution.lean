import QHD.StacksBridge.NoetherHilbert
import Mathlib.LinearAlgebra.Trace

/-! # The trace on the diagonal filtration

For an involution σ preserving A, put B = (σ - 1)A. On the quotient
of A^(p+1) B^q by A^p B^(q+1) the sign is (-1)^q. We compute traces
by factoring the difference from the identity through the next term.
This works without any choice of invariant complements.
-/

noncomputable section

open Module

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]

def dim (A B : Submodule K R) (p q : ℕ) : ℤ :=
  finrank K (A ^ p * B ^ q : Submodule K R)

theorem dim_bound (A B : Submodule K R) [Module.Finite K A] [Module.Finite K B] :
    ∃ m N, ∀ p q, N ≤ q → diff m (dim A B p) q = 0 := by
  obtain ⟨a, ha⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A)
  obtain ⟨b, hb⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B)
  rw [← ha, ← hb]
  exact ⟨b.card, hilbert_bound K a b⟩

theorem finite_block (A B : Submodule K R) [Module.Finite K A] [Module.Finite K B]
    (p q : ℕ) : Module.Finite K (A ^ p * B ^ q : Submodule K R) := by
  obtain ⟨a, ha⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K A)
  obtain ⟨b, hb⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B)
  rw [← ha, ← hb]
  exact blocks_finite a b p q

def skew (σ : R ≃ₐ[K] R) (A : Submodule K R) :=
  A.map (σ.toLinearMap - LinearMap.id)

variable {σ : R ≃ₐ[K] R} {A B : Submodule K R}

theorem skew_le (ha : ∀ z ∈ A, σ z ∈ A) : skew σ A ≤ A := by
  rintro _ ⟨z, hz, rfl⟩
  exact A.sub_mem (ha z hz) hz

theorem skew_action (hs : Function.Involutive σ) (A : Submodule K R) :
    ∀ z ∈ skew σ A, σ z = -z := by
  rintro _ ⟨z, hz, rfl⟩
  change σ (σ z - z) = -(σ z - z)
  rw [map_sub, hs z, neg_sub]

theorem skew_pow (hb : ∀ z ∈ B, σ z = -z) (q : ℕ) :
    ∀ z ∈ B ^ q, (-1 : K)^q • σ z = z := by
  induction q with
  | zero =>
    intro z hz
    rw [pow_zero] at hz
    obtain ⟨r, rfl⟩ := Submodule.mem_one.mp hz
    rw [pow_zero, one_smul, AlgEquiv.commutes]
  | succ q ih =>
    intro z hz
    rw [pow_succ] at hz
    refine Submodule.mul_induction_on hz (C := fun z => (-1 : K)^(q + 1) • σ z = z) ?_ ?_
    · intro u hu v hv
      rw [map_mul, hb _ hv, pow_succ, mul_smul, neg_one_smul, mul_neg,
        neg_neg, ← smul_mul_assoc, ih _ hu]
    · intro u v hu hv
      rw [map_add, smul_add, hu, hv]

theorem next_le (hle : B ≤ A) (p q : ℕ) :
    A ^ p * B ^ (q + 1) ≤ A ^ (p + 1) * B ^ q := by
  rw [pow_succ' B, ← mul_assoc, pow_succ A]
  have h : A ^ p * B ≤ A ^ p * A :=
    Submodule.mul_le.mpr fun _ hy _ hz => Submodule.mul_mem_mul hy (hle hz)
  exact Submodule.mul_le.mpr fun _ hu _ hv => Submodule.mul_mem_mul (h hu) hv

theorem swap_error (ha : ∀ z ∈ A, σ z ∈ A)
    (hb : ∀ z ∈ A, σ z - z ∈ B) (p : ℕ) :
    ∀ z ∈ A ^ (p + 1), σ z - z ∈ A ^ p * B := by
  induction p with
  | zero =>
    change ∀ z ∈ A ^ 1, σ z - z ∈ A ^ 0 * B
    rw [pow_zero, pow_one, one_mul]
    exact hb
  | succ p ih =>
    intro z hz
    rw [pow_succ' A (p + 1)] at hz
    refine Submodule.mul_induction_on hz
      (C := fun z => σ z - z ∈ A ^ (p + 1) * B) ?_ ?_
    · intro u hu v hv
      have h : σ u * (σ v - v) ∈ A ^ (p + 1) * B := by
        rw [pow_succ', mul_assoc]
        exact Submodule.mul_mem_mul (ha _ hu) (ih _ hv)
      rw [map_mul, show σ u * σ v - u * v = σ u * (σ v - v) + v * (σ u - u) by ring]
      exact Submodule.add_mem _ h (Submodule.mul_mem_mul hv (hb _ hu))
    · intro u v hu hv
      rw [map_add, add_sub_add_comm]
      exact Submodule.add_mem _ hu hv

theorem layer_action (ha : ∀ z ∈ A, σ z ∈ A)
    (hab : ∀ z ∈ A, σ z - z ∈ B) (hb : ∀ z ∈ B, σ z = -z) (p q : ℕ)
    (z : R) (hz : z ∈ A ^ (p + 1) * B ^ q) :
    (-1 : K)^q • σ z - z ∈ A ^ p * B ^ (q + 1) := by
  refine Submodule.mul_induction_on hz
    (C := fun z => (-1 : K)^q • σ z - z ∈ A ^ p * B ^ (q + 1)) ?_ ?_
  · intro u hu v hv
    rw [map_mul, ← mul_smul_comm, skew_pow hb q _ hv, ← sub_mul, pow_succ' B,
      ← mul_assoc]
    exact Submodule.mul_mem_mul (swap_error ha hab p _ hu) hv
  · intro u v hu hv
    rw [map_add, smul_add, add_sub_add_comm]
    exact Submodule.add_mem _ hu hv

/-- If T induces the identity on U/V, the normalized operator on
the next term is minus its restriction. -/
theorem trace_step {U V : Submodule K R} [Module.Finite K U] [Module.Finite K V]
    (h : V ≤ U) (T : U →ₗ[K] U) (he : ∀ z, (T z).val - z.val ∈ V) :
    ∃ S : V →ₗ[K] V, (∀ z, (S z).val = -(T (Submodule.inclusion h z)).val) ∧
      LinearMap.trace K U T + LinearMap.trace K V S =
        (finrank K U : K) - finrank K V := by
  let i := Submodule.inclusion h
  let t : U →ₗ[K] V := (U.subtype.comp (T - LinearMap.id)).codRestrict V he
  refine ⟨-(t.comp i) - LinearMap.id, ?_, ?_⟩
  · intro z
    change -((T (i z)).val - z.val) - z.val = -(T (i z)).val
    ring
  · have e : i.comp t = T - LinearMap.id := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      rfl
    have a := LinearMap.trace_comp_comm' t i
    rw [show i ∘ₗ t = T - LinearMap.id from e,
      map_sub (LinearMap.trace K U) T (LinearMap.id : U →ₗ[K] U),
      LinearMap.trace_id] at a
    rw [map_sub (LinearMap.trace K V) (-(t.comp i)) (LinearMap.id : V →ₗ[K] V),
      map_neg (LinearMap.trace K V) (t.comp i), LinearMap.trace_id, ← a]
    ring

set_option maxHeartbeats 600000 in
theorem alt_trace [Module.Finite K A] [Module.Finite K B]
    (ha : ∀ z ∈ A, σ z ∈ A) (hab : ∀ z ∈ A, σ z - z ∈ B)
    (hb : ∀ z ∈ B, σ z = -z) (hle : B ≤ A) (p q : ℕ)
    (T : (A ^ p * B ^ q : Submodule K R) →ₗ[K] (A ^ p * B ^ q : Submodule K R))
    (ht : ∀ z, (T z).val = (-1 : K)^q • σ z.val) :
    (alt (dim A B) p q : K) = LinearMap.trace K _ T := by
  induction p generalizing q with
  | zero =>
    letI := finite_block A B 0 q
    have h : T = LinearMap.id := by
      apply LinearMap.ext
      intro z
      apply Subtype.ext
      exact (ht z).trans (skew_pow hb q _ (by simpa using z.property))
    rw [h, LinearMap.trace_id, alt, dim, Int.cast_natCast]
  | succ p ih =>
    letI := finite_block A B (p + 1) q
    letI := finite_block A B p (q + 1)
    have he : ∀ z, (T z).val - z.val ∈ A ^ p * B ^ (q + 1) := by
      intro z
      rw [ht]
      exact layer_action ha hab hb p q z.val z.property
    obtain ⟨S, hS, e⟩ := trace_step (next_le hle p q) T he
    have u := ih (q + 1) S (by
      intro z
      rw [hS, ht]
      change -((-1 : K)^q • σ z.val) = (-1 : K)^(q + 1) • σ z.val
      rw [pow_succ (-1 : K) q, mul_smul, neg_one_smul, smul_neg])
    rw [alt, layer, Int.cast_sub, Int.cast_sub, u]
    simp only [dim, Int.cast_natCast]
    rw [← e, add_sub_cancel_right]

end QHD.StacksBridge.Noether
