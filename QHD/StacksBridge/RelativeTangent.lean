import QHD.StacksBridge.LinePairing
import QHD.StacksBridge.SurfaceDifferentials
import QHD.Deformation.VerticalSpecialization
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FinitePresentation
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.QuasicoherentCriteria

/-! # The actual relative tangent sheaf

The dual of the relative differentials is coherent, and it is flat over
an affine Dedekind base if the total scheme is flat over that base. No
smoothness or local freeness of the total space is required. The affine
identification is by evaluation on the universal differential.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.CoherenceCriteria
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {X S : Scheme.{u}}

abbrev relativeTangentSheaf (p : X ⟶ S) : X.Modules :=
  dualSheaf p.relativeDifferentials

theorem relativeTangent_coherent (p : X ⟶ S) [IsLocallyNoetherian X]
    [LocallyOfFinitePresentation p] : (relativeTangentSheaf p).IsCoherent :=
  Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf
    p.relativeDifferentials
    (isCoherent_of_isFinitePresentation p.relativeDifferentials
      (Scheme.Hom.isFinitePresentation_relativeDifferentials p))

theorem relativeTangent_presented (p : X ⟶ S) [IsLocallyNoetherian X]
    [LocallyOfFinitePresentation p] : (relativeTangentSheaf p).IsFinitePresentation := by
  have h : (relativeTangentSheaf p).IsCoherent ↔
      (relativeTangentSheaf p).IsFinitePresentation :=
    (coherent_tfae X (relativeTangentSheaf p)).out 1 3
  exact h.mp (relativeTangent_coherent p)

/-- Evaluation on an affine open identifies sections of the actual dual
with the algebraic dual of sections of the source. -/
def affineDualSections (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) :
    Γ(dualSheaf F,U) ≃ₗ[Γ(X,U)] (Γ(F,U) →ₗ[Γ(X,U)] Γ(X,U)) := by
  letI : (structureModule X).IsQuasicoherent := inferInstance
  exact LinearEquiv.ofBijective
    (OpenCech.LinePairing.evaluate F (structureModule X) U)
    (OpenCech.LinePairing.evaluate_bijective F (structureModule X) hU)

/-- On a compatible affine pair the tangent sections are precisely the
relative derivations of the section rings. -/
def relativeTangent_affine (p : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (hUV : U ≤ p ⁻¹ᵁ V) :
    letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
    Γ(relativeTangentSheaf p,U) ≃ₗ[Γ(X,U)]
      Derivation Γ(S,V) Γ(X,U) Γ(X,U) := by
  letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
  let e : KaehlerDifferential Γ(S,V) Γ(X,U) ≃ₗ[Γ(X,U)] Γ(p.relativeDifferentials,U) :=
    (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
      p hU hUV hV).choose.symm.toLinearEquiv
  exact (affineDualSections p.relativeDifferentials hU).trans
    ((LinearEquiv.arrowCongr e.symm (LinearEquiv.refl Γ(X,U) Γ(X,U))).trans
      (KaehlerDifferential.linearMapEquivDerivation Γ(S,V) Γ(X,U)))

/-- A dual is relatively flat on an affine chart over a Dedekind base
when the chart ring is flat. This is the same torsion cancellation as
for the already verified affine relative derivations. -/
theorem dual_flat_sections (p : X ⟶ S) [Flat p] (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ p ⁻¹ᵁ V) [IsDedekindDomain Γ(S,V)] :
    letI : Module Γ(S,V) Γ(dualSheaf F,U) :=
      Module.compHom _ (p.appLE V U hUV).hom
    Module.Flat Γ(S,V) Γ(dualSheaf F,U) := by
  let phi := (p.appLE V U hUV).hom
  letI : Module Γ(S,V) Γ(dualSheaf F,U) := Module.compHom _ phi
  letI : Algebra Γ(S,V) Γ(X,U) := phi.toAlgebra
  letI : Module.Flat Γ(S,V) Γ(X,U) := p.flat_appLE hV hU hUV
  let e := affineDualSections F hU
  letI : Module.IsTorsionFree Γ(S,V) Γ(dualSheaf F,U) := ⟨fun r hr a b hab => by
    apply e.injective
    apply LinearMap.ext
    intro z
    apply Module.Flat.isSMulRegular_of_isRegular (M := Γ(X,U)) hr
    have he := congrArg (fun v : Γ(dualSheaf F,U) => e v z) hab
    change e (phi r • a) z = e (phi r • b) z at he
    simp only [map_smul, LinearMap.smul_apply] at he
    change phi r • e a z = phi r • e b z
    exact he⟩
  infer_instance

/-- Tag 01U4 globalizes the affine cancellation proof. Only the single
affine base open is needed, so no extra hypotheses on section rings
of arbitrary smaller opens enter the statement. -/
theorem dual_flat_over (p : X ⟶ S) [Flat p] [IsAffine S]
    [IsDedekindDomain Γ(S,⊤)] (F : X.Modules)
    [F.IsQuasicoherent] [(dualSheaf F).IsQuasicoherent] :
    IsFlatOver p.toLRSHom.toShHom (dualSheaf F) := by
  first
  | apply ((isFlatOver_tfae p (dualSheaf F)).out 4 1).mp
  | apply ((isFlatOver_tfae p (dualSheaf F)).out 3 0).mp
  refine ⟨PUnit.{u+1}, fun _ => ⊤, IsOpenCover.mk (by simp),
    fun _ => isAffineOpen_top S, ?_⟩
  intro j
  refine ⟨X.affineOpens, fun U => (U : X.Opens), ?_, fun U => U.property, ?_⟩
  · simpa using iSup_affineOpens_eq_top X
  · intro U
    exact dual_flat_sections p F U.property (isAffineOpen_top S) _

theorem relativeTangent_flat (p : X ⟶ S) [Flat p] [IsAffine S]
    [IsDedekindDomain Γ(S,⊤)] [IsLocallyNoetherian X]
    [LocallyOfFinitePresentation p] :
    IsFlatOver p.toLRSHom.toShHom (relativeTangentSheaf p) := by
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (relativeTangentSheaf p).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent (relativeTangentSheaf p)
  exact dual_flat_over p p.relativeDifferentials

end QHD.StacksBridge

#print axioms QHD.StacksBridge.relativeTangent_presented
#print axioms QHD.StacksBridge.relativeTangent_affine
#print axioms QHD.StacksBridge.dual_flat_sections
#print axioms QHD.StacksBridge.relativeTangent_flat
