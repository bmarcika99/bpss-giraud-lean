import QHD.Log.ExteriorSplitting
import QHD.StacksBridge.SurfaceDifferentials
import StacksFrontier.AlgebraicGeometry.AffineExteriorPowerCompare.AffineOpenWedge

/-! # Exact two-forms on the resolution

The universal relative derivation and multiplication in the exterior
algebra define the test sections before any affine comparison is made.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
open Stacks.AffineExteriorPower

namespace CanonicalWedge

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {U W : X.Opens} (p : X ⟶ Spec (.of K))

def test (U : X.Opens) (a b : Γ(X,U)) : Γ(canonicalTwo p,U) :=
  (Scheme.Modules.exteriorAlgebra p.relativeDifferentials).toPresheafGradedAlgebra.homogeneousProd
    (op U) 2 fun i => (Scheme.Modules.exteriorGenerator p.relativeDifferentials).val.app
      (op U) (Tangent.diff p U (![a,b] i))

theorem test_res (h : W ≤ U) (a b : Γ(X,U)) :
    res (canonicalTwo p) h (test p U a b) =
      test p W (X.presheaf.map (homOfLE h).op a) (X.presheaf.map (homOfLE h).op b) := by
  let F := p.relativeDifferentials
  let A := (Scheme.Modules.exteriorAlgebra F).toPresheafGradedAlgebra
  let gen := Scheme.Modules.exteriorGenerator F
  refine (A.homogeneousProd_naturality (homOfLE h).op 2
    (fun i => gen.val.app (op U) (Tangent.diff p U (![a,b] i)))).trans ?_
  refine congrArg (A.homogeneousProd (op W) 2) (funext fun i => ?_)
  refine (PresheafOfModules.naturality_apply gen.val (homOfLE h).op
    (Tangent.diff p U (![a,b] i))).symm.trans ?_
  apply congrArg (fun z : Γ(F,W) => gen.val.app (op W) z)
  fin_cases i
  · exact (p.universalRelativeDerivation.d_map (homOfLE h).op a).symm
  · exact (p.universalRelativeDerivation.d_map (homOfLE h).op b).symm

theorem affine (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    [(resolutionOver ρ f).relativeDifferentials.IsQuasicoherent]
    [Algebra K Γ(X,U)] (base : OverBase ρ f U) (hu : IsAffineOpen U) :
    ∃ e : Volume.TwoForms K Γ(X,U) ≃ₗ[Γ(X,U)] Γ(canonicalTwo (resolutionOver ρ f),U),
      ∀ a b, e (Volume.differentials K a b) = test (resolutionOver ρ f) U a b := by
  let F := (resolutionOver ρ f).relativeDifferentials
  let hext := Scheme.Modules.isExteriorAlgebra_exteriorAlgebra F
  obtain ⟨e,he⟩ := Tangent.affine_differentials ρ f base hu
  let g := affineOpenExteriorPowerΓIso F hu hext 2
  refine ⟨(exteriorPowerCongr e 2).trans g.symm.toLinearEquiv,?_⟩
  intro a b
  let z : Fin 2 → KaehlerDifferential K Γ(X,U) :=
    ![KaehlerDifferential.D K Γ(X,U) a,KaehlerDifferential.D K Γ(X,U) b]
  let w : Fin 2 → Γ(F,U) := fun i => Tangent.diff (resolutionOver ρ f) U (![a,b] i)
  have hw : e.toLinearMap ∘ z = w := by
    funext i
    fin_cases i
    · exact he a
    · exact he b
  change g.inv.hom (exteriorPower.map 2 e.toLinearMap (exteriorPower.ιMulti Γ(X,U) 2 z)) = _
  rw [exteriorPower.map_apply_ιMulti,hw]
  exact affineOpenExteriorPowerΓIso_inv_ιMulti F hu hext 2 w

end CanonicalWedge
end QHD.StacksBridge.OpenCech
