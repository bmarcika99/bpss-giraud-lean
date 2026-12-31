import QHD.StacksBridge.HolomorphicBetti
import QHD.StacksBridge.GiraudSingular

/-! # The holomorphic comparison in the BPSS Giraud proof

Use the analytic complex of a complex surface and the singular complex
of its underlying space. The algebraic input still required is the
termwise coherent comparison for the three sheaves of forms.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite
open Stacks.SheafOfModules.Tensor (ringSheaf)
open Stacks.Cohomology.CechSheaf (SectionRing)
open Stacks.Cech.Hypercohomology
open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

open QHD.Deformation.RationalHomology

open scoped Manifold ContDiff

open AlgebraicGeometry SurfaceRR

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  [Algebra K ℂ] {V : TopCat.{0}} [ChartedSpace CPlane V] [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem holomorphicResolution_of_forms
    (h : FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V)) :
    HolomorphicResolution p (bettiRing V ℂ) (bettiScalars V ℂ) :=
  ⟨holomorphicPlus V, holomorphicAugmentation V, holomorphicPlus_ge V,
    holomorphicPlus_vanish V, h, holomorphic_poincare V⟩

variable [CompactSpace V] [T2Space V]

theorem realized_of_forms
    (h : FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V)) :
    Realized p V ℂ := by
  letI := surface_second_countable V
  exact realized_of_holomorphic p (surface_locally_contractible V)
    (holomorphicResolution_of_forms p h)

theorem hodge_topological_of_forms [IsProper p] [Smooth p]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (h : FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V)) :
    hodgeEuler p = euler4 V ∧ FiniteHomology V ∧ (∀ n : ℕ, 4 < n → Subsingleton (H V n)) :=
  hodge_topological p eqd hd (realized_of_forms p h)

variable [CharZero K] [IsIntegral X] [Smooth p]

theorem tangent_bpss_of_forms (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (h : FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V)) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V :=
  tangent_bpss_of_realization p proj eqd hd (realized_of_forms p h)

variable {J : Type v} [Field J] [CharZero J] {Y : Scheme.{v}} [IsIntegral Y]
  (q : Y ⟶ Spec (.of J)) [Smooth q]
  [Algebra J ℂ] {W : TopCat.{0}} [ChartedSpace CPlane W] [IsManifold 𝓘(ℂ, CPlane) ∞ W]
  [CompactSpace W] [T2Space W]

/-- Apply the comparison on the resolved surface and the smooth fibre. -/
theorem compact_comparisons_of_forms (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hp : FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V))
    (proj' : IsProjectiveMorphism q) (eqd' : TopologicalSpace.Equidimensional Y)
    (hd' : topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞))
    (hq : FormsComparison q (bettiRing W ℂ) (bettiScalars W ℂ) (holomorphicPlus W))
    {ι : Type w} {D F : TopCat.{0}} (j : D ⟶ V) (k : F ⟶ W) [CategoryTheory.Mono j] [CategoryTheory.Mono k]
    (divisor : Exceptional ι D) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH k n) :
    ∃ spaces : SingularReplacement ι F, spaces.resolved = V ∧ spaces.generic = W ∧
      surfaceEuler q (tangentSheaf q) =
        14 * surfaceEuler q (structureModule Y) - 2 * euler4 spaces.generic ∧
      surfaceEuler p (tangentSheaf p) =
        14 * surfaceEuler p (structureModule X) - 2 * euler4 spaces.resolved := by
  exact compact_comparisons p q proj eqd hd (realized_of_forms p hp)
    proj' eqd' hd' (realized_of_forms q hq) j k divisor exterior

end QHD.StacksBridge.HodgeComparison
