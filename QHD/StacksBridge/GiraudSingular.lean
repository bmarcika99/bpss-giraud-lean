import QHD.StacksBridge.SingularGerms
import QHD.StacksBridge.GiraudHodge

/-! # The singular resolution for the BPSS Giraud comparison

Both sides now use the constant sheaf of the comparison field.
Only the holomorphic complex requires a geometric comparison.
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

open Stacks.Cohomology.CechSheaf (abSheaf)

open QHD.Deformation.RationalHomology

section Betti

variable (V : TopCat.{0}) (L : Type) [Field L] [CharZero L]
  [CompactSpace V] [T2Space V] [SecondCountableTopology V]

theorem singularSheaf_flasque (i : ℤ) :
    (abSheaf (singularSheaf V L i)).IsFlasque :=
  germs_flasque_of_secondCountable (bettiRing V L) (bettiScalars V L)
    (singularPlus V L) (singularProjection V L) (singularProjection_germs V L) i

theorem singularResolution (hlc : LocallyContractibleSpace V) :
    SingularResolution (bettiRing V L) (bettiScalars V L) :=
  singularResolution_of_germs (bettiRing V L) (bettiScalars V L)
    (singularPlus V L) (singularAugmentation V L) (singularProjection V L)
    (singularAugmentation_locallyIso L hlc) (singularProjection_germs V L)

theorem betti_of_local_contractibility (hlc : LocallyContractibleSpace V)
    (A : Resolution (bettiRing V L)) (α : coefficients (bettiRing V L) ⟶ A)
    (ha : LocallyIso (bettiRing V L) α) (n : ℤ) :
    Nonempty (hypercohomologyK (bettiRing V L) (bettiScalars V L) A n ≃ₗ[L]
      (cochains L V).homology n) :=
  betti_comparison (bettiRing V L) (bettiScalars V L) (singularResolution V L hlc) A α ha n

/-- The constant sheaf itself computes the dual of rational singular
homology. No analytic resolution or finiteness is needed for this step. -/
theorem constant_sheaf_betti (hlc : LocallyContractibleSpace V) (n : ℕ) :
    Nonempty (hypercohomologyK (bettiRing V L) (bettiScalars V L)
      (coefficients (bettiRing V L)) (n : ℤ) ≃ₗ[L] (H V n →ₗ[ℚ] L)) := by
  let A := coefficients (bettiRing V L)
  have h : LocallyIso (bettiRing V L) (𝟙 A) := by
    intro x
    change QuasiIso (((bettiStalk x L).mapHomologicalComplex (ComplexShape.up ℤ)).map
      (𝟙 A.obj))
    let F := (bettiStalk x L).mapHomologicalComplex (ComplexShape.up ℤ)
    change QuasiIso (F.map (𝟙 A.obj))
    have hF : F.map (𝟙 A.obj) = 𝟙 (F.obj A.obj) := F.map_id _
    rw [hF]
    infer_instance
  obtain ⟨e⟩ := betti_of_local_contractibility V L hlc A (𝟙 A) h n
  exact ⟨e.trans (singularEquiv L V n)⟩

end Betti

open AlgebraicGeometry SurfaceRR

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  {L : Type} [Field L] [CharZero L] [Algebra K L] {V : TopCat.{0}}
  [CompactSpace V] [T2Space V] [SecondCountableTopology V]

theorem realized_of_holomorphic (hlc : LocallyContractibleSpace V)
    (h : HolomorphicResolution p (bettiRing V L) (bettiScalars V L)) :
    Realized p V L :=
  ⟨bettiRing V L, bettiScalars V L, h, singularResolution V L hlc⟩

variable [CharZero K] [IsIntegral X] [Smooth p]

theorem tangent_bpss_of_holomorphic (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hlc : LocallyContractibleSpace V)
    (h : HolomorphicResolution p (bettiRing V L) (bettiScalars V L)) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V :=
  tangent_bpss_of_realization p proj eqd hd (realized_of_holomorphic p hlc h)

variable {J : Type v} [Field J] [CharZero J] {Y : Scheme.{v}} [IsIntegral Y]
  (q : Y ⟶ Spec (.of J)) [Smooth q]
  {E : Type} [Field E] [CharZero E] [Algebra J E] {W : TopCat.{0}}

/-- Apply the comparison on the resolved surface and the smooth fibre. -/
theorem compact_comparisons_of_holomorphic [CompactSpace W] [T2Space W]
    [SecondCountableTopology W] (hV : LocallyContractibleSpace V)
    (hW : LocallyContractibleSpace W)
    (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hp : HolomorphicResolution p (bettiRing V L) (bettiScalars V L))
    (proj' : IsProjectiveMorphism q) (eqd' : TopologicalSpace.Equidimensional Y)
    (hd' : topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞))
    (hq : HolomorphicResolution q (bettiRing W E) (bettiScalars W E))
    {ι : Type w} {D F : TopCat.{0}} (j : D ⟶ V) (k : F ⟶ W)
    [CategoryTheory.Mono j] [CategoryTheory.Mono k]
    (divisor : Exceptional ι D) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH k n) :
    ∃ spaces : SingularReplacement ι F, spaces.resolved = V ∧ spaces.generic = W ∧
      surfaceEuler q (tangentSheaf q) =
        14 * surfaceEuler q (structureModule Y) - 2 * euler4 spaces.generic ∧
      surfaceEuler p (tangentSheaf p) =
        14 * surfaceEuler p (structureModule X) - 2 * euler4 spaces.resolved := by
  exact compact_comparisons p q proj eqd hd (realized_of_holomorphic p hV hp)
    proj' eqd' hd' (realized_of_holomorphic q hW hq) j k divisor exterior

end QHD.StacksBridge.HodgeComparison
