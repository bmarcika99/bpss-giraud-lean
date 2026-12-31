import QHD.StacksBridge.DolbeaultExact
import QHD.StacksBridge.DolbeaultSoft
import QHD.StacksBridge.GiraudFormsComparison

/-! # Vanishing of analytic form cohomology above degree two -/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open AlgebraicGeometry AlgebraicGeometry.Scheme.Hom
open scoped TensorProduct Manifold ContDiff

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

open Dolbeault

variable (V : TopCat.{0}) [ChartedSpace CPlane V] [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  [CompactSpace V] [T2Space V]

theorem holoModuleH_above_two {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [SMulCommClass ℝ ℂ E] [SMulCommClass ℂ ℝ E] [CompleteSpace E]
    {R : FormLaw E} (hR : Dolbeault.Regular R) (q : ℕ) (hq : 2 < q) :
    Subsingleton (holoModuleH V R q) := by
  have hz : IsZero ((underlyingH V q).obj (underlyingForms V R)) :=
    vanish_of_soft_resolution (Dolbeault.augment V hR) (Dolbeault.differential V (firstOp hR))
      (Dolbeault.differential V (lastOp hR)) (augment_mono V hR) (epi_at_two V hR)
      (augment_d V hR) (d_squared V hR) (exact_at_zero V hR) (exact_at_one V hR)
      (smooth_soft V (law0 hR)) (smooth_soft V (law1 hR)) (smooth_soft V (law2 hR)) q hq
  have hu : IsZero ((forgottenH (holoStructure V) q).obj (holoModuleSheaf V R)) :=
    hz.of_iso ((forgetSectionsIso (holoStructure V) q).app (holoModuleSheaf V R))
  exact AddCommGrpCat.subsingleton_of_isZero hu

theorem analytic_vanishing (q : ℕ) (hq : 2 < q) :
    Subsingleton (holoModuleH V functionLaw q) ∧
    Subsingleton (holoModuleH V covectorLaw q) ∧
    Subsingleton (holoModuleH V volumeLaw q) :=
  ⟨holoModuleH_above_two V function_regular q hq,
   holoModuleH_above_two V covector_regular q hq,
   holoModuleH_above_two V volume_regular q hq⟩

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K)) [Algebra K ℂ]

/-- Only eight comparisons remain on a compact connected Hausdorff surface. -/
theorem formsComparison_modules_bounded [IsProper p] [Smooth p] [GeometricallyConnected p]
    [ConnectedSpace V] (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q : ℕ, 0 < q → q ≤ 2 →
        analyticFormComparison p V (structureModule X) functionLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → analyticFormComparison p V p.relativeDifferentials covectorLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → analyticFormComparison p V (canonicalTwo p) volumeLaw q) := by
  rw [formsComparison_modules_reduced p V hd]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1⟩, fun h => ⟨h.1,h.2.1,h.2.2,analytic_vanishing V⟩⟩

end QHD.StacksBridge.HodgeComparison
