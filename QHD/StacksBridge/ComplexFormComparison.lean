import QHD.StacksBridge.SurfaceFormBaseChange
import QHD.StacksBridge.GiraudFormsComparison
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Reduction of the comparison to a scheme over the complex numbers

Only the algebraic scheme changes in these statements. The complex
manifold and all the analytic cohomology groups stay fixed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct Manifold ContDiff Stacks.StandardDerivedModel

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 360000

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

section Euler

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {X Y : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) (r : Y ⟶ Spec (.of L))

theorem surfaceEuler_extension (F : X.Modules) (G : Y.Modules)
    (e : ∀ q, (L ⊗[K] surfaceH p q F) ≃ₗ[L] surfaceH r q G) :
    surfaceEuler r G = surfaceEuler p F := by
  have h (q : ℕ) : hDim (RingHom.id L) r q G = hDim (RingHom.id K) p q F :=
    (e q).symm.finrank_eq.trans Module.finrank_baseChange
  simp only [surfaceEuler, fieldEuler, h]

theorem hodgeEuler_extension [IsSeparated p] [QuasiCompact p] (g : Y ⟶ X)
    (sq : IsPullback g r p (Spec.algebraMap K L)) :
    SurfaceRR.hodgeEuler r = SurfaceRR.hodgeEuler p := by
  unfold SurfaceRR.hodgeEuler
  rw [surfaceEuler_extension p r _ _ (functionExtension p g r sq),
    surfaceEuler_extension p r _ _ (covectorExtension p g r sq),
    surfaceEuler_extension p r _ _ (volumeExtension p g r sq)]

end Euler

variable {K : Type} [Field K] [Algebra K ℂ] {X Y : Scheme.{0}}
  (p : X ⟶ Spec (.of K)) (g : Y ⟶ X) (r : Y ⟶ Spec (.of ℂ))
  (V : TopCat.{0}) [ChartedSpace CPlane V]

theorem comparison_after_extension {F : X.Modules} {G : Y.Modules}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (R : FormLaw E) (q : ℕ)
    (e : (ℂ ⊗[K] surfaceH p q F) ≃ₗ[ℂ] surfaceH r q G) :
    analyticFormComparison p V F R q ↔
      Nonempty (surfaceH r q G ≃ₗ[ℂ] holoModuleH V R q) := by
  constructor
  · rintro ⟨a⟩
    exact ⟨e.symm.trans a⟩
  · rintro ⟨a⟩
    exact ⟨e.trans a⟩

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem formsComparison_over_complex [IsSeparated p] [QuasiCompact p]
    (sq : IsPullback g r p (Spec.algebraMap K ℂ)) :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q, Nonempty (surfaceH r q (structureModule Y) ≃ₗ[ℂ] holoModuleH V functionLaw q)) ∧
      (∀ q, Nonempty (surfaceH r q r.relativeDifferentials ≃ₗ[ℂ] holoModuleH V covectorLaw q)) ∧
      (∀ q, Nonempty (surfaceH r q (canonicalTwo r) ≃ₗ[ℂ] holoModuleH V volumeLaw q)) := by
  simp only [formsComparison_modules_iff p V,
    fun q => comparison_after_extension p r V functionLaw q (functionExtension p g r sq q),
    fun q => comparison_after_extension p r V covectorLaw q (covectorExtension p g r sq q),
    fun q => comparison_after_extension p r V volumeLaw q (volumeExtension p g r sq q)]

theorem formsComparison_over_complex_reduced [IsProper p] [Smooth p]
    [GeometricallyConnected p] [CompactSpace V] [ConnectedSpace V]
    (sq : IsPullback g r p (Spec.algebraMap K ℂ))
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q : ℕ, 0 < q → q ≤ 2 →
        Nonempty (surfaceH r q (structureModule Y) ≃ₗ[ℂ] holoModuleH V functionLaw q)) ∧
      (∀ q : ℕ, q ≤ 2 →
        Nonempty (surfaceH r q r.relativeDifferentials ≃ₗ[ℂ] holoModuleH V covectorLaw q)) ∧
      (∀ q : ℕ, q ≤ 2 →
        Nonempty (surfaceH r q (canonicalTwo r) ≃ₗ[ℂ] holoModuleH V volumeLaw q)) ∧
      (∀ q : ℕ, 2 < q →
        Subsingleton (holoModuleH V functionLaw q) ∧
        Subsingleton (holoModuleH V covectorLaw q) ∧
        Subsingleton (holoModuleH V volumeLaw q)) := by
  simp only [formsComparison_modules_reduced p V hd,
    fun q => comparison_after_extension p r V functionLaw q (functionExtension p g r sq q),
    fun q => comparison_after_extension p r V covectorLaw q (covectorExtension p g r sq q),
    fun q => comparison_after_extension p r V volumeLaw q (volumeExtension p g r sq q)]

end QHD.StacksBridge.HodgeComparison
