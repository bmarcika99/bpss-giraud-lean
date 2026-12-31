import QHD.StacksBridge.HolomorphicColumns
import QHD.StacksBridge.AlgebraicConstants
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Comparison of ordinary cohomology for one sheaf of forms

At degree zero both sides can be read on actual sections. Above
degree two the algebraic group vanishes, also after scalar extension.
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

/-- Ordinary cohomology on the algebraic and analytic surfaces.
No shift or differential occurs in this comparison. -/
def FormComparison (F : X.Modules) (R : FormLaw E) (q : ℕ) : Prop :=
  Nonempty ((ℂ ⊗[K] surfaceH p q F) ≃ₗ[ℂ] formCohomology V R q)

theorem formComparison_zero_iff (F : X.Modules) (R : FormLaw E) :
    FormComparison p V F R 0 ↔
      Nonempty ((ℂ ⊗[K] OpenCech.globalSpace (RingHom.id K) p F) ≃ₗ[ℂ]
        formModule R (⊤ : Opens V)) := by
  let a := LinearEquiv.baseChange K ℂ _ _ (OpenCech.atZero (RingHom.id K) p F)
  let b := formCohomology_zero V R
  constructor
  · rintro ⟨e⟩
    exact ⟨a.symm.trans (e.trans b)⟩
  · rintro ⟨e⟩
    exact ⟨a.trans (e.trans b.symm)⟩

/-- Comparison of functions in degree zero by the two maps from the constants. -/
def compareConstants [CompactSpace V] [ConnectedSpace V]
    (h : Function.Bijective (scalarSections p)) :
    (ℂ ⊗[K] surfaceH p 0 (structureModule X)) ≃ₗ[ℂ] formCohomology V functionLaw 0 :=
  (LinearEquiv.baseChange K ℂ _ _ (algebraicConstants p h).symm).trans
    ((TensorProduct.AlgebraTensorModule.rid K ℂ ℂ).trans (analyticConstants V))

theorem compareConstants_tmul [CompactSpace V] [ConnectedSpace V]
    (h : Function.Bijective (scalarSections p)) (z : ℂ) (c : K) :
    formCohomology_zero V functionLaw
      (compareConstants p V h (z ⊗ₜ[K] algebraicConstants p h c)) =
      holoConstant (⊤ : Opens V) (c • z) := by
  change formCohomology_zero V functionLaw
    ((formCohomology_zero V functionLaw).symm (holoConstantsEquiv V
      ((algebraicConstants p h).symm (algebraicConstants p h c) • z))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply] <;> rfl

variable [IsProper p]

theorem formComparison_constants_of_isAlgClosed [IsAlgClosed K] [IsIntegral X]
    [CompactSpace V] [ConnectedSpace V] :
    FormComparison p V (structureModule X) functionLaw 0 :=
  ⟨compareConstants p V (scalarSections_bijective_of_isAlgClosed p)⟩

theorem formComparison_constants [Smooth p] [GeometricallyConnected p]
    [CompactSpace V] [ConnectedSpace V] :
    FormComparison p V (structureModule X) functionLaw 0 := by
  letI := forms_geometricallyReduced p
  exact ⟨compareConstants p V (scalarSections_bijective p)⟩

theorem extended_surfaceH_vanish
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (F : X.Modules)
    (q : ℕ) (hq : 2 < q) : Subsingleton (ℂ ⊗[K] surfaceH p q F) := by
  have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le K p F
    (d := 2) (i := q) hd hq
  letI : Subsingleton (cohomologyOverField K p F q) := ModuleCat.subsingleton_of_isZero hz
  letI : Subsingleton (surfaceH p q F) :=
    ⟨fun _ _ => (overFieldIso p F q).toLinearEquiv.symm.injective (Subsingleton.elim _ _)⟩
  infer_instance

theorem formComparison_high_iff
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (F : X.Modules) (R : FormLaw E) (q : ℕ) (hq : 2 < q) :
    FormComparison p V F R q ↔ Subsingleton (formCohomology V R q) := by
  letI := extended_surfaceH_vanish p hd F q hq
  constructor
  · rintro ⟨e⟩
    exact ⟨fun _ _ => e.symm.injective (Subsingleton.elim _ _)⟩
  · intro h
    letI := h
    exact ⟨LinearEquiv.ofBijective
      (0 : (ℂ ⊗[K] surfaceH p q F) →ₗ[ℂ] formCohomology V R q)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩⟩

end QHD.StacksBridge.HodgeComparison
