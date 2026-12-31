import QHD.StacksBridge.CoherentFormComparison
import QHD.StacksBridge.AnalyticHodgeEuler

/-! # The surface comparison for the holomorphic de Rham complex

The comparison used by analytic_euler is equivalent to three ordinary
cohomology comparisons. For a smooth proper geometrically connected
surface and a compact connected complex surface, remove the constants
and split off the analytic vanishing in high degrees.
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

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem formColumn_iff (i q : ℕ) {F : X.Modules} {R : FormLaw E}
    (t : relativeDifferentialForms p i ≅ F)
    (s : Nonempty (formCohomology V R q ≃ₗ[ℂ] holoColumn V i q)) :
    Nonempty ((ℂ ⊗[K] surfaceH p q (relativeDifferentialForms p i)) ≃ₗ[ℂ]
      holoColumn V i q) ↔ FormComparison p V F R q := by
  let a := LinearEquiv.baseChange K ℂ _ _ (fieldEquiv (RingHom.id K) p q t)
  obtain ⟨b⟩ := s
  constructor
  · rintro ⟨e⟩
    exact ⟨a.symm.trans (e.trans b.symm)⟩
  · rintro ⟨e⟩
    exact ⟨a.trans (e.trans b)⟩

theorem formsComparison_iff :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q, FormComparison p V (structureModule X) functionLaw q) ∧
      (∀ q, FormComparison p V p.relativeDifferentials covectorLaw q) ∧
      (∀ q, FormComparison p V (canonicalTwo p) volumeLaw q) := by
  let e₀ : relativeDifferentialForms p (0 : ℤ) ≅ structureModule X :=
    (_root_.SheafOfModules.algebras _ p.relativeDifferentials).exteriorPieceIso_zero
  let e₁ : relativeDifferentialForms p (1 : ℤ) ≅ p.relativeDifferentials :=
    Scheme.Modules.exteriorPowerOneIsoSelf p.relativeDifferentials
  let e₂ : relativeDifferentialForms p (2 : ℤ) ≅ canonicalTwo p := Iso.refl _
  have f₀ := fun q => formColumn_iff p V (R := functionLaw) 0 q e₀ (functionColumn V q)
  have f₁ := fun q => formColumn_iff p V (R := covectorLaw) 1 q e₁ (covectorColumn V q)
  have f₂ := fun q => formColumn_iff p V (R := volumeLaw) 2 q e₂ (volumeColumn V q)
  constructor
  · intro h
    exact ⟨fun q => (f₀ q).mp (h 0 (by decide) q),
      fun q => (f₁ q).mp (h 1 (by decide) q),
      fun q => (f₂ q).mp (h 2 (by decide) q)⟩
  · rintro ⟨h₀, h₁, h₂⟩ i hi q
    interval_cases i
    · exact (f₀ q).mpr (h₀ q)
    · exact (f₁ q).mpr (h₁ q)
    · exact (f₂ q).mpr (h₂ q)

variable [IsProper p] [Smooth p] [GeometricallyConnected p]
  [CompactSpace V] [ConnectedSpace V]

theorem formsComparison_zero_zero :
    Nonempty ((ℂ ⊗[K] surfaceH p 0 (relativeDifferentialForms p (0 : ℤ))) ≃ₗ[ℂ]
      holoColumn V 0 0) := by
  let e₀ : relativeDifferentialForms p (0 : ℤ) ≅ structureModule X :=
    (_root_.SheafOfModules.algebras _ p.relativeDifferentials).exteriorPieceIso_zero
  exact (formColumn_iff p V (R := functionLaw) 0 0 e₀ (functionColumn V 0)).mpr
    (formComparison_constants p V)

/-- The eight remaining comparisons and the analytic upper bound.
Both implications use the same coefficient field and the same sheaves. -/
theorem formsComparison_reduced
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) :
    FormsComparison p (bettiRing V ℂ) (bettiScalars V ℂ) (holomorphicPlus V) ↔
      (∀ q : ℕ, 0 < q → q ≤ 2 → FormComparison p V (structureModule X) functionLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → FormComparison p V p.relativeDifferentials covectorLaw q) ∧
      (∀ q : ℕ, q ≤ 2 → FormComparison p V (canonicalTwo p) volumeLaw q) ∧
      (∀ q : ℕ, 2 < q →
        Subsingleton (formCohomology V functionLaw q) ∧
        Subsingleton (formCohomology V covectorLaw q) ∧
        Subsingleton (formCohomology V volumeLaw q)) := by
  rw [formsComparison_iff p V]
  constructor
  · rintro ⟨a, b, c⟩
    refine ⟨fun q _ _ => a q, fun q _ => b q, fun q _ => c q, fun q hq => ?_⟩
    exact ⟨(formComparison_high_iff p V hd (structureModule X) functionLaw q hq).mp (a q),
      (formComparison_high_iff p V hd p.relativeDifferentials covectorLaw q hq).mp (b q),
      (formComparison_high_iff p V hd (canonicalTwo p) volumeLaw q hq).mp (c q)⟩
  · rintro ⟨a, b, c, h⟩
    refine ⟨fun q => ?_, fun q => ?_, fun q => ?_⟩
    · by_cases hq : q ≤ 2
      · by_cases hz : q = 0
        · subst q
          exact formComparison_constants p V
        · exact a q (by omega) hq
      · exact (formComparison_high_iff p V hd (structureModule X) functionLaw q (by omega)).mpr
          (h q (by omega)).1
    · by_cases hq : q ≤ 2
      · exact b q hq
      · exact (formComparison_high_iff p V hd p.relativeDifferentials covectorLaw q (by omega)).mpr
          (h q (by omega)).2.1
    · by_cases hq : q ≤ 2
      · exact c q hq
      · exact (formComparison_high_iff p V hd (canonicalTwo p) volumeLaw q (by omega)).mpr
          (h q (by omega)).2.2

end QHD.StacksBridge.HodgeComparison
