import QHD.StacksBridge.AnalyticColumnEmbeddings
import QHD.StacksBridge.AnalyticCutDescent

/-! # The six comparison maps from two pencils and three finite dimensions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

open scoped Stacks.StandardDerivedModel Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

open Stacks.Ample

section Analytic

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) (L : Y.Modules) [IsInvertibleModule Y L]

def powerZeroIso : analyticPowers f L 0 ≅ holoModuleSheaf V functionLaw := by
  letI := formAdjoint_iso f (R := functionLaw) (functionMorphism f)
    (SurfaceRR.line_rank (SurfaceRR.unit_line Y)) (function_comparison_frames f)
  exact (_root_.pullback f).mapIso (tensorPowModuleZeroIso Y L) ≪≫
    asIso (formAdjoint f (R := functionLaw) (functionMorphism f))

def powerOneIso : analyticPowers f L 1 ≅ pullModule f L :=
  (_root_.pullback f).mapIso (tensorPowModuleOneIso Y L)

theorem power_finiteness_of_iso (q : ℕ) {n : ℕ} {M : _root_.Modules (holoSpace V)}
    (e : analyticPowers f L n ≅ M) (h : FiniteDimensional ℂ ((analyticH (V := V) q).obj M)) :
    FiniteDimensional ℂ (twistH q (analyticPowers f L) n) := by
  letI := h
  exact Module.Finite.equiv (((analyticH (V := V) q).mapIso e).symm.toLinearEquiv)

theorem power_vanishing_of_pencils [IsManifold 𝓘(ℂ,CPlane) ∞ V] [CompactSpace V] [T2Space V]
    (cuts : SectionCuts (analyticPowers f L))
    (h₀ : FiniteDimensional ℂ (holoModuleH V functionLaw 2))
    (h₁ : FiniteDimensional ℂ ((analyticH (V := V) 1).obj (pullModule f L)))
    (h₂ : FiniteDimensional ℂ ((analyticH (V := V) 2).obj (pullModule f L))) :
    AnalyticPowerVanishing (analyticPowers f L) := by
  apply analytic_powers_of_cuts (surfaceCuts_of_sectionCuts cuts)
    (power_finiteness_of_iso f L 1 (powerOneIso f L) h₁)
    (power_finiteness_of_iso f L 2 (powerOneIso f L) h₂)
    (power_finiteness_of_iso f L 2 (powerZeroIso f L) h₀)
  let e := ((analyticH (V := V) 3).mapIso (powerZeroIso f L)).toLinearEquiv
  have hz : Subsingleton (holoModuleH V functionLaw 3) := (analytic_vanishing V 3 (by decide)).1
  exact ⟨fun x y => e.injective (hz.elim (e x) (e y))⟩

end Analytic

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [ConnectedSpace (complexManifoldSpace p)]
    (L : (complexScheme p).Modules) [IsInvertibleModule (complexScheme p) L]

theorem positive_comparisons_of_pencils (hp : IsProjectiveMorphism p)
    (hL : Stacks.Ample.IsAmple (complexScheme p) L)
    (cuts : letI := smoothSurfaceAtlas p eqd hd
            SectionCuts (analyticPowers (holomorphicMap p eqd hd) L))
    (h₀ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ (holoModuleH (complexManifoldSpace p) functionLaw 2))
    (h₁ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ ((analyticH (V := complexManifoldSpace p) 1).obj
            (pullModule (holomorphicMap p eqd hd) L)))
    (h₂ : letI := smoothSurfaceAtlas p eqd hd
          FiniteDimensional ℂ ((analyticH (V := complexManifoldSpace p) 2).obj
            (pullModule (holomorphicMap p eqd hd) L))) :
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (functionComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (covectorComparisonMap p eqd hd q)) ∧
    (∀ q : ℕ, 0 < q → q ≤ 2 → Function.Bijective (volumeComparisonMap p eqd hd q)) := by
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p hp).1
  letI : T2Space (complexManifoldSpace p) := (complexFibre_topology p hp).2.1
  exact positive_comparisons_of_power_vanishing p eqd hd L hp hL
    (power_vanishing_of_pencils (holomorphicMap p eqd hd) L cuts h₀ h₁ h₂)

end QHD.StacksBridge.Analytification
