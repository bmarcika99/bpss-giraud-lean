import QHD.Geometry.LogSections
import QHD.GoodCharacteristic.Matrix

/-! # The zero-residue polynomial matching argument over the coefficient field -/

noncomputable section

namespace QHD.Geometry
open QHD.Numerical QHD.Algebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K]
    {U : Type*} [AddCommGroup U] [Module K U] {M : Intersection ι} {z : RCycle ι}

theorem ZeroCoordinates.vanish_of_det_ne_zero (Z : ZeroCoordinates M z K U)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent)
    (hdet : ((M.principal (interiorVertices M z)).integralMatrix.det : K) ≠ 0) :
    ∀ x i, Z.tangent x i = 0 := by
  intro x i
  by_cases hi : i ∈ interiorVertices M z
  · obtain ⟨lam,hdiag,hrecip,hrow⟩ := M.tangential_matching_rows (interiorVertices M z)
      simple Z.points Z.transition (Z.polynomial x) (Z.tangent x) Z.distinct
      (Z.degree x) (Z.leading x) Z.reciprocal (Z.matching x)
    exact M.principal_twisted_kernel_of_det_ne_zero _ hdet lam (Z.tangent x)
      hdiag hrecip forest hrow i hi
  · exact Z.outside x i hi

theorem ZeroCoordinates.vanish_of_principalBadInteger (Z : ZeroCoordinates M z K U)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (forest : LeafPeelable M.Adjacent) (hbad : (M.principalBadInteger : K) ≠ 0) :
    ∀ x i, Z.tangent x i = 0 :=
  Z.vanish_of_det_ne_zero simple forest (M.principal_det_ne_zero_of_badInteger hbad _)

end QHD.Geometry
