import QHD.Algebra.PrincipalMatrix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Intersection kernels over an arbitrary coefficient field

Negative definiteness proves that the integral determinants are nonzero;
it does not prove that they stay nonzero in the coefficient field. The
following lemmas isolate exactly the required arithmetic hypothesis, and
retain the forest gauge argument used in the characteristic-zero proof.
-/

noncomputable section

open scoped Matrix

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Intersection ι)

def integralMatrix : Matrix ι ι ℤ := Matrix.of M.entry

def coefficientMatrix (K : Type*) [Field K] : Matrix ι ι K :=
  Matrix.of fun i j => (M.entry i j : K)

theorem coefficientMatrix_eq_map (K : Type*) [Field K] :
    M.coefficientMatrix K = (Int.castRingHom K).mapMatrix M.integralMatrix := by
  ext i j
  rfl

/-- The nonzero integral determinant follows from rational row surjectivity.
The argument uses a right inverse and does not depend on the target field. -/
theorem integralMatrix_det_ne_zero : M.integralMatrix.det ≠ 0 := by
  classical
  let A := M.coefficientMatrix ℚ
  have ex (j : ι) : ∃ v : RCycle ι, M.row v = fun i => if i = j then 1 else 0 :=
    M.row_surjective _
  choose v hv using ex
  let B : Matrix ι ι ℚ := Matrix.of fun i j => v j i
  have hab : A * B = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    change M.row (v j) i = if i = j then 1 else 0
    exact congrFun (hv j) i
  have hd := congrArg Matrix.det hab
  rw [Matrix.det_mul, Matrix.det_one] at hd
  have ha : A.det ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact zero_ne_one hd
  intro h
  have he := (Int.castRingHom ℚ).map_det M.integralMatrix
  rw [← M.coefficientMatrix_eq_map ℚ, h, map_zero] at he
  exact ha he.symm

/-- The adjugate calculation works in every field in which the integral
determinant is nonzero. -/
theorem row_kernel_of_det_ne_zero {K : Type*} [Field K]
    (hdet : (M.integralMatrix.det : K) ≠ 0) (x : ι → K)
    (hx : ∀ i, (∑ j, (M.entry i j : K) * x j) = 0) : ∀ i, x i = 0 := by
  classical
  let A := M.coefficientMatrix K
  have ha : A.det ≠ 0 := by
    have he := (Int.castRingHom K).map_det M.integralMatrix
    rw [← M.coefficientMatrix_eq_map K] at he
    exact fun h => hdet (he.trans h)
  have hz : A *ᵥ x = 0 := by
    funext i
    rw [Matrix.mulVec_apply_eq_sum]
    exact hx i
  have hm : A.adjugate *ᵥ (A *ᵥ x) = A.det • x := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hz] at hm
  have hzero : A.det • x = 0 := by
    rw [← hm]
    simp
  intro i
  have hi := congrFun hzero i
  change A.det * x i = 0 at hi
  exact (mul_eq_zero.mp hi).resolve_left ha

/-- All principal determinants, including the empty determinant 1.
This is deliberately a sufficient rather than a minimal set of bad primes. -/
def principalBadInteger : ℤ := by
  classical
  exact ∏ s : Finset ι, (M.principal s).integralMatrix.det

theorem principalBadInteger_ne_zero : M.principalBadInteger ≠ 0 := by
  classical
  unfold principalBadInteger
  exact Finset.prod_ne_zero_iff.mpr fun s _ => (M.principal s).integralMatrix_det_ne_zero

theorem principal_det_ne_zero_of_badInteger {K : Type*} [Field K]
    (h : (M.principalBadInteger : K) ≠ 0) (s : Finset ι) :
    ((M.principal s).integralMatrix.det : K) ≠ 0 := by
  classical
  have hd : (M.principal s).integralMatrix.det ∣ M.principalBadInteger := by
    unfold principalBadInteger
    exact Finset.dvd_prod_of_mem _ (Finset.mem_univ s)
  obtain ⟨q,hq⟩ := hd
  intro hz
  apply h
  rw [hq, Int.cast_mul, hz, zero_mul]

/-- A forest gauge removes reciprocal twists over an arbitrary field.
The only additional hypothesis is the determinant in that field. -/
theorem twisted_kernel_of_det_ne_zero {K : Type*} [Field K]
    (hdet : (M.integralMatrix.det : K) ≠ 0)
    (lam : ι → ι → K) (τ : ι → K)
    (diag : ∀ i, lam i i = 1)
    (recip : ∀ i j, M.Adjacent i j → lam i j * lam j i = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (hτ : ∀ i, (∑ j, (M.entry i j : K) * lam i j * τ j) = 0) :
    ∀ i, τ i = 0 := by
  classical
  obtain ⟨c,hc,hg⟩ := QHD.Algebra.forest_gauge_all M.Adjacent lam
    (fun _ _ h => M.adjacent_symm h) (fun i h => h.1 rfl) recip forest
  let σ : ι → K := fun i => τ i / c i
  have he : ∀ i, τ i = c i * σ i := by
    intro i
    dsimp [σ]
    field_simp [hc i] <;> ring
  have hrow : ∀ i, (∑ j, (M.entry i j : K) * lam i j * τ j) =
      c i * (∑ j, (M.entry i j : K) * σ j) := by
    intro i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j
      rw [diag i, mul_one, he i]
      ring
    · by_cases hp : 0 < M.entry i j
      · have h'g := hg i j ⟨h,hp⟩
        rw [he j]
        calc
          (M.entry i j : K) * lam i j * (c j * σ j) =
              (M.entry i j : K) * (lam i j * c j) * σ j := by ring
          _ = c i * ((M.entry i j : K) * σ j) := by rw [h'g]; ring
      · have hz : M.entry i j = 0 := le_antisymm (le_of_not_gt hp) (M.offdiag i j h)
        simp [hz]
  have hσ : ∀ i, (∑ j, (M.entry i j : K) * σ j) = 0 := by
    intro i
    have hh := hτ i
    rw [hrow i] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hc i)
  have hzero := M.row_kernel_of_det_ne_zero hdet σ hσ
  intro i
  rw [he i,hzero i,mul_zero]

theorem principal_twisted_kernel_of_det_ne_zero {K : Type*} [Field K] (s : Finset ι)
    (hdet : ((M.principal s).integralMatrix.det : K) ≠ 0)
    (lam : ι → ι → K) (τ : ι → K)
    (diag : ∀ i ∈ s, lam i i = 1)
    (recip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → lam i j * lam j i = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (hτ : ∀ i ∈ s, (∑ j ∈ s, (M.entry i j : K) * lam i j * τ j) = 0) :
    ∀ i ∈ s, τ i = 0 := by
  classical
  let A := M.principal s
  let L : s → s → K := fun i j => lam i.val j.val
  let T : s → K := fun i => τ i.val
  have hdiag : ∀ i, L i i = 1 := fun i => diag i.val i.property
  have hrecip : ∀ i j, A.Adjacent i j → L i j * L j i = 1 := by
    intro i j h
    exact recip i.val i.property j.val j.property ((M.principal_adjacent s i j).mp h)
  have hrow : ∀ i : s, (∑ j : s, (A.entry i j : K) * L i j * T j) = 0 := by
    intro i
    change (∑ j : s, (M.entry i.val j.val : K) * lam i.val j.val * τ j.val) = 0
    calc
      (∑ j : s, (M.entry i.val j.val : K) * lam i.val j.val * τ j.val) =
          ∑ j ∈ s, (M.entry i.val j : K) * lam i.val j * τ j :=
        Finset.sum_finset_coe (fun j => (M.entry i.val j : K) * lam i.val j * τ j) s
      _ = 0 := hτ i.val i.property
  have hh := A.twisted_kernel_of_det_ne_zero hdet L T hdiag hrecip
    (M.principal_leafPeelable s forest) hrow
  intro i hi
  exact hh ⟨i,hi⟩

end QHD.Numerical.Intersection
