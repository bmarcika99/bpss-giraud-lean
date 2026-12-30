import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-! The normal Euler contraction on a single exceptional component.
After a logarithmic connection is restricted to that component, its
normal operator is a scalar r and its tangential operator is an arbitrary
k-linear map T. This module proves exactness of the resulting local
three-term complex. It does NOT identify these vector spaces with
sections of geometric sheaves; that is a later task. -/

namespace QHD.Geometry

variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]

/-- In a logarithmic basis the two differential components are r and T. -/
def normalD0 (r : K) (T : V →ₗ[K] V) : V → V × V := fun x => (r • x, T x)

def normalD1 (r : K) (T : V →ₗ[K] V) : V × V → V := fun x => r • x.2 - T x.1

def normalH1 (r : K) : V × V → V := fun x => r⁻¹ • x.1

def normalH2 (r : K) : V → V × V := fun x => (0, r⁻¹ • x)

theorem normal_complex (r : K) (T : V →ₗ[K] V) (x : V) :
    normalD1 r T (normalD0 r T x) = 0 := by
  simp [normalD1, normalD0]

theorem normal_contract_zero (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) (x : V) :
    normalH1 r (normalD0 r T x) = x := by
  simp [normalH1, normalD0, smul_smul, hr]

theorem normal_contract_two (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) (x : V) :
    normalD1 r T (normalH2 r x) = x := by
  simp [normalD1, normalH2, smul_smul, hr]

theorem normal_contract_one (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) (x : V × V) :
    normalD0 r T (normalH1 r x) + normalH2 r (normalD1 r T x) = x := by
  rcases x with ⟨a,b⟩
  apply Prod.ext
  · simp [normalD0, normalH1, normalH2, normalD1, smul_smul, hr]
  · change T (r⁻¹ • a) + r⁻¹ • (r • b - T a) = b
    rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hr, one_smul]
    abel

theorem normalD0_injective (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) :
    Function.Injective (normalD0 r T) := by
  intro x y he
  have h := congrArg (normalH1 r) he
  rw [normal_contract_zero r hr T x, normal_contract_zero r hr T y] at h
  exact h

theorem normalD1_surjective (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) :
    Function.Surjective (normalD1 r T) := by
  intro x
  exact ⟨normalH2 r x, normal_contract_two r hr T x⟩

theorem normal_exact_middle (r : K) (hr : r ≠ 0) (T : V →ₗ[K] V) (y : V × V) :
    normalD1 r T y = 0 ↔ ∃ x, normalD0 r T x = y := by
  constructor
  · intro h
    refine ⟨normalH1 r y,?_⟩
    have hc := normal_contract_one r hr T y
    have hz : normalH2 r (0 : V) = 0 := by
      apply Prod.ext <;> simp [normalH2]
    rw [h,hz,add_zero] at hc
    exact hc
  · rintro ⟨x,hx⟩
    rw [← hx]
    exact normal_complex r T x

/-- Every positive rational residue, shifted by a nonnegative integral
multiplicity, remains nonzero after extension to a characteristic-zero
field. Hence all the preceding contractions apply. -/
theorem shifted_residue_ne_zero [Algebra ℚ K] (r : ℚ) (hr : 0 < r) (n : ℕ) :
    algebraMap ℚ K (r + (n : ℚ)) ≠ 0 := by
  have hpos : 0 < r + (n : ℚ) := by positivity
  intro he
  have hh : r + (n : ℚ) = 0 := (algebraMap ℚ K).injective (by simpa using he)
  exact (ne_of_gt hpos) hh

end QHD.Geometry

#print axioms QHD.Geometry.normal_contract_one
#print axioms QHD.Geometry.normal_exact_middle
#print axioms QHD.Geometry.shifted_residue_ne_zero
