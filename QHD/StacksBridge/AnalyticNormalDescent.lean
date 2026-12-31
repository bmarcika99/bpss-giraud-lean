import QHD.StacksBridge.AnalyticOpenDensity
import QHD.StacksBridge.NormalPowerDescent
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! # Descent of holomorphic functions with a uniform denominator

Analytic connectedness and point detection give integrality on the
complex scheme. Smoothness gives normality. On each nonempty affine
open the common denominator criterion now applies to the actual map
from regular functions to holomorphic functions.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 460000

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)] {U : (complexScheme p).Opens}

include eqd hd in
theorem integral_of_connected_analytic_surface : AlgebraicGeometry.IsIntegral (complexScheme p) := by
  letI := smoothSurfaceAtlas p eqd hd
  let f := holomorphicMap p eqd hd
  constructor
  · obtain ⟨x⟩ := (inferInstance : Nonempty (complexManifoldSpace p))
    exact ⟨f.hom.base x⟩
  intro W hW
  let j := holomorphicValue f W
  haveI : NoZeroDivisors Γ(complexScheme p,W) := by
    refine ⟨fun {a b} h => ?_⟩
    by_cases ha : a = 0
    · exact Or.inl ha
    right
    apply holomorphicValue_injective p eqd hd W
    apply regular_factor_cancel p eqd hd a ha
    change j a * j b = j a * j 0
    rw [← map_mul, h, map_zero, mul_zero]
  exact NoZeroDivisors.to_isDomain _

include eqd hd in
theorem affine_surface_integrallyClosed [Nonempty U] (hU : IsAffineOpen U) :
    IsIntegrallyClosed Γ(complexScheme p,U) := by
  letI := complex_projection_smooth p
  letI := integral_of_connected_analytic_surface p eqd hd
  have hn := isNormal_of_isRegular _ (isRegular_of_smooth_over_field (complexProjection p))
  exact (isNormal_iff_forall_affineOpen_normal _).mp hn ⟨U, hU⟩ inferInstance

theorem regular_of_common_denominator [Nonempty U] (hU : IsAffineOpen U) :
    letI := smoothSurfaceAtlas p eqd hd
    let f := holomorphicMap p eqd hd
    let j := holomorphicValue f U
    ∀ z : holoRing (holoOpen f U), (∃ d : Γ(complexScheme p,U), d ≠ 0 ∧
      ∀ n : ℕ, ∃ a : Γ(complexScheme p,U), j a = j d * z ^ n) →
      ∃ a : Γ(complexScheme p,U), j a = z := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := complex_projection_smooth p
  letI := integral_of_connected_analytic_surface p eqd hd
  letI := affine_surface_integrallyClosed p eqd hd hU
  letI : IsLocallyNoetherian (complexScheme p) :=
    LocallyOfFiniteType.isLocallyNoetherian (complexProjection p)
  letI : IsNoetherianRing Γ(complexScheme p,U) :=
    IsLocallyNoetherian.component_noetherian (⟨U, hU⟩ : (complexScheme p).affineOpens)
  let j := holomorphicValue (holomorphicMap p eqd hd) U
  refine fun z h => ?_
  obtain ⟨d, hd', hpow⟩ := h
  obtain ⟨a, ha⟩ := descend_all_powers j (holomorphicValue_injective p eqd hd U) d hd' z hpow
  exact ⟨a, regular_factor_cancel p eqd hd d hd' (j a) z ha⟩

end QHD.StacksBridge.Analytification
