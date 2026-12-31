import QHD.StacksBridge.ProjectiveSaturation

/-! # Degree zero on a standard open

If x is a homogeneous coordinate and i its inverse in the ambient
ring, the chart algebra is K[iA]. The q-th power of the ideal of
normalized equations has underlying K-space K[iA] (iB)^q.
-/

noncomputable section

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

variable {K : Type*} {R : Type*} [Field K] [CommRing R] [Algebra K R]
  {A B : Submodule K R} {x i z : R}

def scaleSpace (c : R) (A : Submodule K R) : Submodule K R :=
  A.map (LinearMap.mulLeft K c)

theorem scale_mem (c : R) (hz : z ∈ A) : c * z ∈ scaleSpace c A := ⟨z, hz, rfl⟩

theorem mem_scale (hi : x * i = 1) : z ∈ scaleSpace i A ↔ x * z ∈ A := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    change x * (i * t) ∈ A
    rwa [← mul_assoc, hi, one_mul]
  · intro h
    have e : i * x = 1 := (mul_comm _ _).trans hi
    simpa only [← mul_assoc, e, one_mul] using scale_mem i h

theorem scale_mul (r s : R) (A B : Submodule K R) :
    scaleSpace r A * scaleSpace s B = scaleSpace (r * s) (A * B) := by
  apply le_antisymm
  · refine Submodule.mul_le.mpr ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    change r * u * (s * v) ∈ _
    rw [mul_mul_mul_comm]
    exact scale_mem _ (Submodule.mul_mem_mul hu hv)
  · rintro _ ⟨z, hz, rfl⟩
    refine Submodule.mul_induction_on hz
      (C := fun z => r * s * z ∈ scaleSpace r A * scaleSpace s B) ?_ ?_
    · intro u hu v hv
      rw [mul_mul_mul_comm]
      exact Submodule.mul_mem_mul (scale_mem r hu) (scale_mem s hv)
    · intro u v hu hv
      rw [mul_add]
      exact Submodule.add_mem _ hu hv

theorem scale_pow (r : R) (A : Submodule K R) (n : ℕ) :
    scaleSpace r A ^ n = scaleSpace (r ^ n) (A ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    ext z
    rw [mem_scale (x := (1 : R)) (i := (1 : R)) (by simp), one_mul]
  | succ n ih => rw [pow_succ, ih, scale_mul, pow_succ r, pow_succ A]

theorem powers_increase (h : (1 : R) ∈ A) : Monotone (fun k : ℕ => A ^ k) := by
  apply monotone_nat_of_le_succ
  intro k z hz
  change z ∈ A ^ (k + 1)
  rw [pow_succ]
  simpa only [mul_one] using Submodule.mul_mem_mul hz h

theorem power_to_ring (A : Submodule K R) (k : ℕ) :
    A ^ k ≤ (Algebra.adjoin K (A : Set R)).toSubmodule := by
  let S := Algebra.adjoin K (A : Set R)
  induction k with
  | zero =>
    rw [pow_zero]
    exact Submodule.one_le.mpr S.one_mem
  | succ k ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun _ hu _ hv => S.mul_mem (ih hu) (Algebra.subset_adjoin hv)

theorem ring_to_power (h : (1 : R) ∈ A) (hz : z ∈ Algebra.adjoin K (A : Set R)) :
    ∃ k : ℕ, z ∈ A ^ k := by
  induction hz using Algebra.adjoin_induction with
  | mem u hu => exact ⟨1, by rw [pow_one]; exact hu⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩⟩
  | add u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨max m n, Submodule.add_mem _ (powers_increase h (le_max_left m n) hm)
      (powers_increase h (le_max_right m n) hn)⟩
  | mul u v _ _ hu hv =>
    obtain ⟨m, hm⟩ := hu
    obtain ⟨n, hn⟩ := hv
    exact ⟨m + n, by rw [pow_add]; exact Submodule.mul_mem_mul hm hn⟩

theorem times_increase (h : (1 : R) ∈ A) (B : Submodule K R) :
    Monotone (fun k : ℕ => A ^ k * B) :=
  fun _ _ he => Submodule.mul_le.mpr fun _ hu _ hv =>
    Submodule.mul_mem_mul (powers_increase h he hu) hv

theorem ring_times (h : (1 : R) ∈ A) :
    z ∈ (Algebra.adjoin K (A : Set R)).toSubmodule * B ↔ ∃ k : ℕ, z ∈ A ^ k * B := by
  constructor
  · intro hz
    refine Submodule.mul_induction_on hz (C := fun z => ∃ k : ℕ, z ∈ A ^ k * B) ?_ ?_
    · intro u hu v hv
      obtain ⟨k, hk⟩ := ring_to_power h hu
      exact ⟨k, Submodule.mul_mem_mul hk hv⟩
    · rintro u v ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨max m n, Submodule.add_mem _ (times_increase h B (le_max_left m n) hm)
        (times_increase h B (le_max_right m n) hn)⟩
  · rintro ⟨k, hk⟩
    exact (Submodule.mul_le.mpr (fun _ hu _ hv =>
      Submodule.mul_mem_mul (power_to_ring A k hu) hv) :
        A ^ k * B ≤ (Algebra.adjoin K (A : Set R)).toSubmodule * B) hk

def coordinateAlgebra (A : Submodule K R) (i : R) : Subalgebra K R :=
  Algebra.adjoin K (scaleSpace i A : Set R)

def affinePower (A B : Submodule K R) (i : R) (q : ℕ) : Submodule K R :=
  (coordinateAlgebra A i).toSubmodule * scaleSpace i B ^ q

theorem affine_zero (A B : Submodule K R) (i : R) :
    affinePower A B i 0 = (coordinateAlgebra A i).toSubmodule := by
  rw [affinePower, pow_zero, mul_one]

theorem normalized_one (hx : x ∈ A) (hi : x * i = 1) : (1 : R) ∈ scaleSpace i A :=
  (mem_scale hi).mpr (by rwa [mul_one])

theorem affine_power_iff (hx : x ∈ A) (hi : x * i = 1) (q : ℕ) :
    z ∈ affinePower A B i q ↔ ∃ k : ℕ, x ^ (k + q) * z ∈ A ^ k * B ^ q := by
  unfold affinePower coordinateAlgebra
  rw [ring_times (normalized_one hx hi)]
  refine exists_congr fun k => ?_
  rw [scale_pow, scale_pow, scale_mul, ← pow_add]
  exact mem_scale (by rw [← mul_pow, hi, one_pow])

/-- After division by the frame x^(n+q) the numerator is a section
of the q-th power of the ideal generated by B/x. -/
theorem affine_numerator (hx : x ∈ A) (hi : x * i = 1) (q n : ℕ) :
    i ^ (n + q) * z ∈ affinePower A B i q ↔
      ∃ k : ℕ, x ^ k * z ∈ A ^ (n + k) * B ^ q := by
  unfold affinePower coordinateAlgebra
  rw [ring_times (normalized_one hx hi)]
  have step (k : ℕ) :
      i ^ (n + q) * z ∈ scaleSpace i A ^ (n + k) * scaleSpace i B ^ q ↔
        x ^ k * z ∈ A ^ (n + k) * B ^ q := by
    rw [scale_pow, scale_pow, scale_mul, ← pow_add,
      mem_scale (x := x ^ (n + k + q)) (i := i ^ (n + k + q)) (by rw [← mul_pow, hi, one_pow]),
      ← mul_assoc, show n + k + q = k + (n + q) by omega, pow_add x k,
      mul_assoc (x ^ k) (x ^ (n + q)) (i ^ (n + q)), ← mul_pow, hi, one_pow, mul_one]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (step k).mp
      (times_increase (normalized_one hx hi) _ (Nat.le_add_left k n) hk)⟩
  · rintro ⟨k, hk⟩
    exact ⟨n + k, (step k).mpr hk⟩

end QHD.StacksBridge.Noether
