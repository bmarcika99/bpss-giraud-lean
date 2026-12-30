import QHD.GoodCharacteristic.Matrix

/-! # Characteristic-zero specialization of the determinant criterion -/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The twisted system only on the chosen subset: no equations or
reciprocity conditions at exterior vertices are required. -/
theorem principal_twisted_kernel (M : Intersection ι) (s : Finset ι)
    (lam : ι → ι → K) (τ : ι → K)
    (diag : ∀ i ∈ s, lam i i = 1)
    (recip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → lam i j * lam j i = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (hτ : ∀ i ∈ s, (∑ j ∈ s, (M.entry i j : K) * lam i j * τ j) = 0) :
    ∀ i ∈ s, τ i = 0 := by
  letI : CharZero K := ⟨by
    intro m n h
    apply Nat.cast_injective (R := ℚ)
    apply (algebraMap ℚ K).injective
    simpa using h⟩
  have hdet : ((M.principal s).integralMatrix.det : K) ≠ 0 := by
    exact_mod_cast (M.principal s).integralMatrix_det_ne_zero
  exact M.principal_twisted_kernel_of_det_ne_zero s hdet lam τ diag recip forest hτ

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.principal
#print axioms QHD.Numerical.Intersection.principal_twisted_kernel
