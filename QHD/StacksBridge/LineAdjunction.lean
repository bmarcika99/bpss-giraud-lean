import QHD.StacksBridge.CartierComponents
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.SchemeShortExact
import StacksFrontier.AlgebraicGeometry.ConormalComparison.DefiningIdealConormalBridge
import StacksFrontier.AlgebraicGeometry.CurveDegreeDeterminant
import StacksFrontier.AlgebraicGeometry.Modules.FiniteBiproducts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerShortExactIso
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
import StacksFrontier.AlgebraicGeometry.ProjEulerSequence.Exactness
import StacksFrontier.AlgebraicGeometry.ProjTwistRank.Basic
import StacksFrontier.AlgebraicGeometry.ProjChartKernel.Basic
import StacksFrontier.AlgebraicGeometry.ProjTwistDegreeOneCover.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveBundleSplitting.KernelConstantRank
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalInduced
import StacksFrontier.AlgebraicGeometry.DeRham.ExteriorPowerPullback

/-! # Adjunction along a closed projective line

The conormal sequence is exact because the curve is smooth over the field.
Its determinant gives the degree of the restricted canonical sheaf. This
computation does not use a root of a divisor class on the resolution.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Stacks.Divisors Stacks.PicardUFD Stacks.ConormalSequenceRight
open Stacks.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)
open MonoidalCategory
open scoped AlgebraicGeometry

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {K A : Type u} [Field K] [CommRing A] {X Z : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

namespace LineAdjunction

open Stacks.Algebraization

/-- Identify the ideal used by the conormal complex with the negative
twist for the ideal datum of the given immersion. This permits an
arbitrary parametrization of the closed curve. -/
def negativeIso (j : Z ⟶ X) [IsClosedImmersion j] :
    Stacks.ClosedImmersion.idealSheaf j.toLRSHom.toShHom ≅ cartierNegativeTwist j.ker := by
  let t := _root_.SheafOfModules.unitToPushforwardObjUnit j.toRingCatSheafHom
  have ha (U : X.affineOpens) :
      (kernelSubmodule t).toSubmodule.obj (op U.val) =
        (idealPowerMultiple j.ker 1 (structureModule X)).toSubmodule.obj (op U.val) := by
    rw [kernelSubmodule_toSubmodule_obj,idealModule_obj_affine,j.ker_apply]
    apply Submodule.ext
    intro x
    exact Iff.rfl
  have e : kernelSubmodule t = idealPowerMultiple j.ker 1 (structureModule X) :=
    le_antisymm (submodule_le_of_affine _ _ fun U => (ha U).le)
      (submodule_le_of_affine _ _ fun U => (ha U).ge)
  refine (kernelSubmoduleIso t).symm ≪≫ ?_
  rw [e]
  exact idealNegativeIso j.ker

def conormalIso (j : Z ⟶ X) [IsClosedImmersion j] :
    Stacks.AlgebraicGeometry.RegularIdealSheaf.conormalSheaf j ≅
      (Scheme.Modules.pullback j).obj (cartierNegativeTwist j.ker) :=
  Stacks.Conormal.DefiningIdealBridge.conormalSheafBridge j ≪≫
    (Stacks.ClosedImmersion.pullbackIdealSheafIso _
      j.coborderRange.ι.toLRSHom.toShHom j.toLRSHom.toShHom
      (show (j.liftCoborder ≫ j.coborderRange.ι).toLRSHom.toShHom = _ by
        rw [Scheme.Hom.liftCoborder_ι])).symm ≪≫
    (Scheme.Modules.pullback j).mapIso (negativeIso j)

@[instance_reducible]
local instance lineAdjunctionModulesMonoidal (Y : AlgebraicGeometry.Scheme.{u}) :
    MonoidalCategory Y.Modules :=
  Stacks.SheafOfModules.sheafTensorMonoidal Y.sheaf.obj Y.ringCatSheaf.property

private def lineBiproductSplitting {Y : Scheme.{u}} (L : Y.Modules) :
    (ShortComplex.mk (biproduct.ι (fun _ : Fin 2 => L) 0)
      (biproduct.π (fun _ : Fin 2 => L) 1) (by simp)).Splitting where
  r := biproduct.π (fun _ : Fin 2 => L) 0
  s := biproduct.ι (fun _ : Fin 2 => L) 1
  f_r := biproduct.ι_π_self _ _
  s_g := biproduct.ι_π_self _ _
  id := by
    change biproduct.π (fun _ : Fin 2 => L) 0 ≫ biproduct.ι (fun _ : Fin 2 => L) 0 +
      biproduct.π (fun _ : Fin 2 => L) 1 ≫ biproduct.ι (fun _ : Fin 2 => L) 1 = 𝟙 _
    rw [← biproduct.total, Fin.sum_univ_succ (n := 1)]
    simp

private def lineExteriorPowerTensorExteriorPowerIso
    {Y : Scheme.{u}} {E' E E'' : Y.Modules}
    (f : E' ⟶ E) (g : E ⟶ E'') (w : f ≫ g = 0)
    (hS : (ShortComplex.mk f g w).ShortExact) (r' k : ℕ)
    [hE' : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E' r']
    [hE'' : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E'' (k + 1)] :
    (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj
          (Scheme.Modules.exteriorPower E' (r' : ℤ))).obj
            (Scheme.Modules.exteriorPower E'' ((k + 1 : ℕ) : ℤ))) ≅
      Scheme.Modules.exteriorPower E ((r' + (k + 1 : ℕ) : ℕ) : ℤ) :=
  @asIso _ _ _ _ _ (@Stacks.SheafOfModules.TopWedge.isIso_detComparison _ Y.sheaf E' E E''
    (_root_.SheafOfModules.algebras _ E') (_root_.SheafOfModules.algebras _ E)
    (_root_.SheafOfModules.algebras _ E'') f g w hS.exact hS.mono_f hS.epi_g r' k hE' hE'')

private def lineBiproductFinSuccIso {C : Type*} [Category C] [Preadditive C]
    [HasFiniteBiproducts C] [HasBinaryBiproducts C]
    (n : ℕ) (f : Fin (n + 1) → C) :
    (⨁ f) ≅ (f 0) ⊞ (⨁ (fun i : Fin n => f i.succ)) where
  hom := biproduct.desc (fun j =>
    Fin.cases (motive := fun j => f j ⟶ _) biprod.inl
      (fun i => biproduct.ι (fun i : Fin n => f i.succ) i ≫ biprod.inr) j)
  inv := biprod.desc (biproduct.ι f 0)
    (biproduct.desc (fun i => biproduct.ι f i.succ))
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun j => ?_
    induction j using Fin.cases <;> simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · apply biproduct.hom_ext'
      intro i
      simp

private def lineBiproductFinOneIso {Y : Scheme.{u}} (L : Y.Modules) :
    (⨁ fun _ : Fin 1 => L) ≅ L where
  hom := biproduct.π (fun _ : Fin 1 => L) 0
  inv := biproduct.ι (fun _ : Fin 1 => L) 0
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ fun i => ?_
    rw [Subsingleton.elim i 0]
    simp
  inv_hom_id := biproduct.ι_π_self _ _

private def lineBiproductFinTwoIso {Y : Scheme.{u}} (L : Y.Modules) :
    (⨁ fun _ : Fin 2 => L) ≅ L ⊞ L :=
  (lineBiproductFinSuccIso 1 (fun _ : Fin 2 => L)) ≪≫
    biprod.mapIso (Iso.refl L) (lineBiproductFinOneIso L)

private def lineExteriorPowerBiproductSuccIsoZero
    {Y : Scheme.{u}} (L : Y.Modules)
    [hL : SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} L 1] :
    (((Stacks.SheafOfModules.Tensor.sheafTensor
        ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj L).obj
          (Scheme.Modules.exteriorPower (⨁ fun _ : Fin 1 => L) (1 : ℤ))) ≅
      Scheme.Modules.exteriorPower (⨁ fun _ : Fin 2 => L) (2 : ℤ) :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).mapIso
        (Scheme.Modules.exteriorPowerOneIsoSelf L).symm).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨Y.toRingedSpace.presheaf, Y.toRingedSpace.IsSheaf⟩).obj
        (Scheme.Modules.exteriorPower L (1 : ℤ))).mapIso
      (Scheme.Modules.exteriorPowerOneIsoSelf (⨁ fun _ : Fin 1 => L) ≪≫
        lineBiproductFinOneIso L ≪≫
        (Scheme.Modules.exteriorPowerOneIsoSelf L).symm) ≪≫
    lineExteriorPowerTensorExteriorPowerIso
      (biproduct.ι (fun _ : Fin 2 => L) 0)
      (biproduct.π (fun _ : Fin 2 => L) 1)
      (by simp)
      (lineBiproductSplitting L).shortExact
      1 0 (hE' := hL) (hE'' := hL) ≪≫
    eqToIso (by norm_num)

private def lineExteriorPowerBiproductTwistIso (K : Type u) [Field K] :
    Scheme.Modules.exteriorPower
      (⨁ fun _ : Fin 2 =>
        AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheafModule (polyGrading K 1) (-1))
      (2 : ℤ) ≅
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1) (-2) := by
  let L : (pLine K).Modules :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1) (-1)
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank L 1 :=
    Stacks.AlgebraicGeometry.ProjTwistRank.isFiniteLocallyFreeOfRank_twistingSheaf K 1 (-1)
  exact (lineExteriorPowerBiproductSuccIsoZero L).symm ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj L).mapIso
      (Scheme.Modules.exteriorPowerOneIsoSelf (⨁ fun _ : Fin 1 => L) ≪≫
        lineBiproductFinOneIso L) ≪≫
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading K 1)
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 1) (-1) (-1) ≪≫
    eqToIso (congrArg (AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1))
      (by norm_num))

private theorem projectiveLineRelativeDifferentialsRankOne (K : Type u) [Field K] :
    SheafOfModules.IsFiniteLocallyFreeOfRank
      (Scheme.Hom.relativeDifferentials (projToSpecCoeff K 1)) 1 := by
  let S : ShortComplex (pLine K).Modules :=
    ShortComplex.mk
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerFirstArrow K 1)
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerSurjection K 1)
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerFirstArrow_comp_eulerSurjection K 1)
  have hS : S.ShortExact :=
    Stacks.AlgebraicGeometry.ProjEulerSequence.shortExact_eulerSequence K 1
  let L : (pLine K).Modules :=
    AlgebraicGeometry.ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1) (-1)
  have hL : SheafOfModules.IsFiniteLocallyFreeOfRank L 1 :=
    Stacks.AlgebraicGeometry.ProjTwistRank.isFiniteLocallyFreeOfRank_twistingSheaf K 1 (-1)
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank L 1 := hL
  have hM : SheafOfModules.IsFiniteLocallyFreeOfRank S.X₂ 2 := by
    change SheafOfModules.IsFiniteLocallyFreeOfRank (⨁ fun _ : Fin 2 => L) 2
    have hMpoint : Scheme.Modules.IsFiniteLocallyFreeOfRank
        (⨁ fun _ : Fin 2 => L) 2 := by
      intro x
      obtain ⟨U, hx, ⟨e⟩⟩ :=
        ((Scheme.Modules.isFiniteLocallyFreeOfRank_iff L 1).2 hL) x
      let F := Scheme.Modules.restrictFunctor U.ι
      change F.obj L ≅
        SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 1)) at e
      haveI : PreservesFiniteBiproducts F := Functor.preservesFiniteBiproductsOfAdditive F
      haveI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
      let eFree :
          (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 1)) ⊞
            SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 1))) ≅
          SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 2)) :=
        biprod.isoCoprod _ _ ≪≫
          SheafOfModules.freeSumIso (R := U.toScheme.ringCatSheaf)
            (ULift.{u} (Fin 1)) (ULift.{u} (Fin 1)) ≪≫
          (SheafOfModules.freeFunctor (R := U.toScheme.ringCatSheaf)).mapIso
            ((Equiv.ulift.sumCongr Equiv.ulift).trans
              (finSumFinEquiv.trans Equiv.ulift.symm)).toIso
      let e2 : F.obj (⨁ fun _ : Fin 2 => L) ≅
          SheafOfModules.free (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin 2)) :=
        F.mapIso (lineBiproductFinTwoIso L) ≪≫
          F.mapBiprod L L ≪≫ biprod.mapIso e e ≪≫ eFree
      exact ⟨U, hx, ⟨e2⟩⟩
    exact (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ _).mp hMpoint
  have hUnit : SheafOfModules.IsInvertible
      (pLine K).presheaf (pLine K).ringCatSheaf.property S.X₃ := by
    change SheafOfModules.IsInvertible (pLine K).presheaf
      (pLine K).ringCatSheaf.property (SheafOfModules.unit (pLine K).ringCatSheaf)
    exact Stacks.SheafOfModules.isInvertible_unit _ _
  have hker : SheafOfModules.IsFiniteLocallyFreeOfRank (kernel S.g) 1 :=
    Stacks.ProjectiveBundleSplitting.isFiniteLocallyFreeOfRank_kernel_of_epi_isInvertible
      S.g hS.epi_g hUnit 0 hM
  let phi : S.X₁ ⟶ kernel S.g := kernel.lift S.g S.f S.zero
  have hphiMono : CategoryTheory.Mono phi := by
    have hcomp : CategoryTheory.Mono (phi ≫ kernel.ι S.g) := by
      simpa [phi] using hS.mono_f
    exact (CategoryTheory.mono_comp_iff_of_mono
      (g := phi) (f := kernel.ι S.g)).mp hcomp
  have hphiEpi : Epi phi := (ShortComplex.exact_iff_epi_kernel_lift S).mp hS.exact
  haveI : CategoryTheory.Mono phi := hphiMono
  haveI : CategoryTheory.Epi phi := hphiEpi
  haveI : IsIso phi := isIso_of_mono_of_epi phi
  have he : S.X₁ ≅ kernel S.g := asIso phi
  have hOmega : SheafOfModules.IsFiniteLocallyFreeOfRank S.X₁ 1 :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso he.symm hker
  simpa [S, Stacks.AlgebraicGeometry.ProjEulerSequence.projDifferentials] using hOmega

def canonicalIso (K : Type u) [Field K] :
    Scheme.Hom.relativeDifferentials (projToSpecCoeff K 1) ≅ pLineTwist K (-2) := by
  have hOmega := projectiveLineRelativeDifferentialsRankOne K
  exact (ρ_ _).symm ≪≫
    (whiskerLeftIso _ (Scheme.Modules.exteriorPowerOneIsoSelf _)).symm ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pLine K).toRingedSpace.presheaf, (pLine K).toRingedSpace.IsSheaf⟩).mapIso
        (Scheme.Modules.exteriorPowerOneIsoSelf
          (Scheme.Hom.relativeDifferentials (projToSpecCoeff K 1))).symm).app _ ≪≫
    lineExteriorPowerTensorExteriorPowerIso
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerFirstArrow K 1)
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerSurjection K 1)
      (Stacks.AlgebraicGeometry.ProjEulerSequence.eulerFirstArrow_comp_eulerSurjection K 1)
      (Stacks.AlgebraicGeometry.ProjEulerSequence.shortExact_eulerSequence K 1)
      1 0 (hE' := hOmega)
      (hE'' := Stacks.AlgebraicGeometry.ProjTwistRank.isFiniteLocallyFreeOfRank_unit K 1) ≪≫
    lineExteriorPowerBiproductTwistIso K

/-- Taking determinants after identifying the ends of the sequence
avoids any splitting assumption on its middle term. -/
def determinant (S : ShortComplex (pLine K).Modules) (h : S.ShortExact)
    {d e : ℤ} (a : S.X₁ ≅ pLineTwist K d) (b : S.X₃ ≅ pLineTwist K e) :
    Scheme.Modules.exteriorPower S.X₂ 2 ≅ pLineTwist K (d + e) := by
  have ra := SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} a.symm
    (Stacks.AlgebraicGeometry.ProjTwistRank.isFiniteLocallyFreeOfRank_twistingSheaf K 1 d)
  have rb := SheafOfModules.IsFiniteLocallyFreeOfRank.of_iso.{u,u,u} b.symm
    (Stacks.AlgebraicGeometry.ProjTwistRank.isFiniteLocallyFreeOfRank_twistingSheaf K 1 e)
  let ed := Scheme.Modules.exteriorPowerOneIsoSelf (X := pLine K) S.X₁ ≪≫ a
  let ee := Scheme.Modules.exteriorPowerOneIsoSelf (X := pLine K) S.X₃ ≪≫ b
  exact (lineExteriorPowerTensorExteriorPowerIso (Y := pLine K) S.f S.g S.zero
      h 1 0 (hE' := ra) (hE'' := rb)).symm ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor
      ⟨(pLine K).toRingedSpace.presheaf,(pLine K).toRingedSpace.IsSheaf⟩).mapIso ed).app _ ≪≫
    ((Stacks.SheafOfModules.Tensor.sheafTensor _).obj _).mapIso ee ≪≫
    Stacks.AlgebraicGeometry.ProjTwistDegreeOneCover.twistMultiplicationIso (polyGrading K 1)
      (Stacks.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading K 1) d e

theorem twist_eq {d e : ℤ} (a : pLineTwist K d ≅ pLineTwist K e) : d = e := by
  apply (twistPicardHom_bijective K).1
  rw [twistPicardHom_apply,twistPicardHom_apply]
  exact ((pLine K).picardClass_eq_iff _ _ _ _).mpr ⟨a⟩

end LineAdjunction

abbrev canonicalTwo (p : X ⟶ Spec (.of K)) : X.Modules :=
  Scheme.Modules.exteriorPower (Scheme.Hom.relativeDifferentials p) 2

theorem EmbeddedLine.adjunction (C : EmbeddedLine ρ f)
    (p : X ⟶ Spec (.of K)) (hbase : C.j ≫ p = projToSpecCoeff K 1)
    (inv : InvertibleLine (canonicalTwo p))
    (I : X.IdealSheafData) [IsEffectiveCartierDivisor I] (ideal : C.j.ker = I) :
    C.degree (X.picardClass (canonicalTwo p) inv) =
      -C.degree (Stacks.Divisors.picardClass I) + (-2) := by
  letI := C.closed
  have smooth : Smooth (C.j ≫ p) := by
    rw [hbase]
    letI : SmoothOfRelativeDimension 1 (projToSpecCoeff K 1) :=
      Stacks.AlgebraicGeometry.ProjPolyChart.smoothOfRelativeDimension_projToSpecCoeff K 1
    exact SmoothOfRelativeDimension.smooth 1 (projToSpecCoeff K 1)
  let S := conormalShortComplex C.j p
  have h : S.ShortExact := conormalShortComplex_shortExact C.j p smooth
  have n : InvertibleLine (cartierNegativeTwist I) := isInvertible_negativeTwist_picard I
  obtain ⟨a⟩ := C.pullback_iso (cartierNegativeTwist I) n
  have ne : X.picardClass (cartierNegativeTwist I) n = -Stacks.Divisors.picardClass I :=
    negativeTwistPicardClass_eq_neg I
  rw [ne,map_neg] at a
  let c : S.X₁ ≅ (Scheme.Modules.pullback C.j).obj (cartierNegativeTwist I) :=
    LineAdjunction.conormalIso C.j ≪≫
      (Scheme.Modules.pullback C.j).mapIso (eqToIso (congrArg cartierNegativeTwist ideal))
  let b : S.X₃ ≅ pLineTwist K (-2) := by
    change Scheme.Hom.relativeDifferentials (C.j ≫ p) ≅ _
    rw [hbase]
    exact LineAdjunction.canonicalIso K
  obtain ⟨w⟩ := C.pullback_iso (canonicalTwo p) inv
  exact LineAdjunction.twist_eq (w.symm ≪≫
    Scheme.Modules.exteriorPowerPullbackIso C.j (Scheme.Hom.relativeDifferentials p) 2 ≪≫
    LineAdjunction.determinant S h (c ≪≫ a) b)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.LineAdjunction.negativeIso
#print axioms QHD.StacksBridge.LineAdjunction.conormalIso
#print axioms QHD.StacksBridge.LineAdjunction.canonicalIso
#print axioms QHD.StacksBridge.LineAdjunction.determinant
#print axioms QHD.StacksBridge.EmbeddedLine.adjunction
