import QHD.StacksBridge.ProjectiveComponents
import StacksFrontier.AlgebraicGeometry.PicardUFD.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.PicardGroup.PullbackHom
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete

/-! # Degrees of the actual component quotients

Use the normalized comparison with the closed pushforward (Stacks 0EL1)
and the classification of line bundles on the projective line (0BXJ).
A change of representative is made before pullback. This takes care of
the sheaf represented by the unit ideal multiple at cycle zero.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Stacks.PicardUFD Stacks.SheafOfModules
universe u v

namespace QHD.StacksBridge
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

abbrev InvertibleLine (F : X.Modules) : Prop :=
  Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F

def twistClassEquiv (K : Type u) [Field K] : ℤ ≃+ (pLine K).picardGroup :=
  AddEquiv.ofBijective (twistPicardHom K 1) (twistPicardHom_bijective K)

namespace EmbeddedLine

variable (Y : EmbeddedLine ρ f)

def degree : X.picardGroup →+ ℤ :=
  (twistClassEquiv K).symm.toAddMonoidHom.comp (pullbackPicardHom Y.j)

theorem class_degree (c : X.picardGroup) :
    twistPicardHom K 1 (Y.degree c) = pullbackPicardHom Y.j c :=
  (twistClassEquiv K).apply_symm_apply _

theorem pullback_iso (L : X.Modules) (hL : InvertibleLine L) :
    Nonempty ((Scheme.Modules.pullback Y.j).obj L ≅
      pLineTwist K (Y.degree (X.picardClass L hL))) := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L := hL
  have hp : InvertibleLine ((Scheme.Modules.pullback Y.j).obj L) :=
    Stacks.RingedSpace.modulePullback_isInvertible Y.j.toLRSHom.toShHom L
  apply ((pLine K).picardClass_eq_iff _ _ hp
    (isInvertible_twistingSheaf K 1 (Y.degree (X.picardClass L hL)))).mp
  have e := Y.class_degree (X.picardClass L hL)
  rw [twistPicardHom_apply, pullbackPicardHom_picardClass] at e
  exact e.symm

/-- The comparison uses the scheme-theoretic kernel. Equality of reduced
supports would be insufficient for this step. -/
def quotientIso (I : X.IdealSheafData) (hI : Y.j.ker = I)
    (F : X.Modules) [F.IsQuasicoherent] :
    cycleQuotient I F ≅
      (Scheme.Modules.pushforward Y.j).obj ((Scheme.Modules.pullback Y.j).obj F) := by
  letI : IsClosedImmersion Y.j := Y.closed
  exact Stacks.Algebraization.idealQuotientPushforwardIso I 1 F Y.j
    (by rw [pow_one, hI])

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {E : ι → X.IdealSheafData}

theorem component_iso {i : ι} (hI : Y.j.ker = E i)
    {F : X.Modules} [F.IsCoherent] {W : ICycle ι} {L : X.Modules}
    (e : twisted E F W ≅ L) (hL : InvertibleLine L) :
    Nonempty (onComponent E F W i ≅ Y.push (Y.degree (X.picardClass L hL))) := by
  letI := twisted_qc E F W
  obtain ⟨a⟩ := Y.pullback_iso L hL
  exact ⟨Y.quotientIso (integralCycleIdeal E (basisCycle i))
    (hI.trans (ideal_basis E i).symm)
    (twisted E F W) ≪≫
    (Scheme.Modules.pushforward Y.j).mapIso ((Scheme.Modules.pullback Y.j).mapIso e ≪≫ a)⟩

theorem component_zero {i : ι} (hI : Y.j.ker = E i) {L : X.Modules}
    [L.IsCoherent] (hL : InvertibleLine L) :
    Nonempty (onComponent E L 0 i ≅ Y.push (Y.degree (X.picardClass L hL))) := by
  refine Y.component_iso (E := E) (i := i) (F := L) (W := 0) hI ?_ hL
  unfold twisted
  rw [integralCycleIdeal_zero]
  letI := _root_.isQuasicoherent_of_isCoherent L
  letI := unit_twist_iso L
  exact asIso (cycleTwistι 1 L)

end EmbeddedLine
end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.pullback_iso
#print axioms QHD.StacksBridge.EmbeddedLine.component_iso
