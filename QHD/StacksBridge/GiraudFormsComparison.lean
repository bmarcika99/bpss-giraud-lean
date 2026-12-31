import QHD.StacksBridge.OrdinaryFormComparison
import QHD.StacksBridge.HolomorphicModuleCohomology

/-! # Reduction to cohomology over the analytic structure sheaf

All analytic terms below use modules over holomorphic functions. The
comparison with the constant coefficient sheaf and the index shifts
have already been accounted for. A comparison between the algebraic
surface and the complex manifold is still required.
-/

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

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  [Algebra K ℂ] (V : TopCat.{0}) [ChartedSpace CPlane V]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def analyticFormComparison (F : X.Modules) (R : FormLaw E) (q : ℕ) : Prop :=
  Nonempty ((ℂ ⊗[K] surfaceH p q F) ≃ₗ[ℂ] holoModuleH V R q)

theorem formComparison_module_iff (F : X.Modules) (R : FormLaw E) (q : ℕ) :
    FormComparison p V F R q ↔ analyticFormComparison p V F R q := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.trans (holoModuleEquiv V R q).symm⟩
  · rintro ⟨e⟩
    exact ⟨e.trans (holoModuleEquiv V R q)⟩

theorem analyticFormComparison_zero_iff (F : X.Modules) (R : FormLaw E) :
    analyticFormComparison p V F R 0 ↔
      Nonempty ((ℂ ⊗[K] OpenCech.globalSpace (RingHom.id K) p F) ≃ₗ[ℂ]
        formModule R (⊤ : Opens V)) :=
  (formComparison_module_iff p V F R 0).symm.trans (formComparison_zero_iff p V F R)

theorem analyticFormComparison_constants [IsProper p] [IsAlgClosed K] [IsIntegral X]
    [CompactSpace V] [ConnectedSpace V] :
    analyticFormComparison p V (structureModule X) functionLaw 0 :=
  (formComparison_module_iff p V (structureModule X) functionLaw 0).mp
    (formComparison_constants_of_isAlgClosed p V)

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem formsComparison_modules_iff :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q, analyticFormComparison p V (structureModule X) functionLaw q) ∧
      (∀ q, analyticFormComparison p V p.relativeDifferentials covectorLaw q) ∧
      (∀ q, analyticFormComparison p V (canonicalTwo p) volumeLaw q) := by
  simp only [formsComparison_iff p V, formComparison_module_iff]

theorem formsComparison_modules_reduced [IsProper p] [Smooth p] [GeometricallyConnected p]
    [CompactSpace V] [ConnectedSpace V]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q : ℕ, 0 < q → q ≤ 2 →
        analyticFormComparison p V (structureModule X) functionLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → analyticFormComparison p V p.relativeDifferentials covectorLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → analyticFormComparison p V (canonicalTwo p) volumeLaw q) ∧
      (∀ q : ℕ, 2 < q →
        Subsingleton (holoModuleH V functionLaw q) ∧
        Subsingleton (holoModuleH V covectorLaw q) ∧
        Subsingleton (holoModuleH V volumeLaw q)) := by
  simp only [formsComparison_reduced p V hd, formComparison_module_iff,
    holoModuleH_vanish_iff]

end QHD.StacksBridge.HodgeComparison
