import QHD.StacksBridge.HolomorphicDeRham
import QHD.StacksBridge.SurfaceChartTopology
import QHD.StacksBridge.SingularGerms

/-! # Holomorphic de Rham cohomology and singular cohomology

Both augmentations are quasi-isomorphisms on stalks. This comparison
only uses the complex manifold and its underlying topological space.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open QHD.Deformation.RationalHomology

open scoped Manifold ContDiff

variable (V : TopCat.{0}) [ChartedSpace CPlane V] [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  [CompactSpace V] [T2Space V]

theorem holomorphic_betti (n : ℤ) :
    Nonempty (hypercohomologyK (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) n ≃ₗ[ℂ]
      (cochains ℂ V).homology n) := by
  letI := surface_second_countable V
  have hs := singularResolution_of_germs (bettiRing V ℂ) (bettiScalars V ℂ)
    (singularPlus V ℂ) (singularAugmentation V ℂ) (singularProjection V ℂ)
    (singularAugmentation_locallyIso ℂ (surface_locally_contractible V))
    (singularProjection_germs V ℂ)
  exact betti_comparison (bettiRing V ℂ) (bettiScalars V ℂ) hs
    (holomorphicPlus V) (holomorphicAugmentation V) (holomorphic_poincare V) n

theorem holomorphic_singular_dual (n : ℕ) :
    Nonempty (hypercohomologyK (bettiRing V ℂ) (bettiScalars V ℂ)
      (holomorphicPlus V) (n : ℤ) ≃ₗ[ℂ] (H V n →ₗ[ℚ] ℂ)) := by
  obtain ⟨e⟩ := holomorphic_betti V n
  exact ⟨e.trans (singularEquiv ℂ V n)⟩

end QHD.StacksBridge.HodgeComparison
