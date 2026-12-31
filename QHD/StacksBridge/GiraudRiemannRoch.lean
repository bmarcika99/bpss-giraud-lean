import QHD.StacksBridge.SurfaceRRBasic
import QHD.StacksBridge.TangentAction
import QHD.Deformation.RationalHomology

/-! # Surface Riemann–Roch in the BPSS compact comparison

Write H = χ(O) − χ(Ω¹) + χ(ω) and δ = χ(ω) − χ(O).
The algebraic calculation gives χ(T) = 2χ(O) + K² − H − δ.
The projective diagonal argument proves δ = 0 and Noether's formula
without importing the general derived-duality machinery.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)
open QHD.Deformation.RationalHomology

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}

theorem unit_line (X : Scheme.{u}) : Line (unit X) :=
  Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf

def dualUnitIso (X : Scheme.{u}) : dualSheaf (unit X) ≅ unit X :=
  (Stacks.SheafOfModules.Invertible.tensorProductRightUnitor X.presheaf
    X.ringCatIsSheaf (dualSheaf (unit X))).symm ≪≫ evalIso (unit X) (unit_line X)

variable (p : X ⟶ Spec (.of K))

/-- The canonical self-intersection in the Euler pairing. -/
def canonicalSquare : ℤ := intersection p (canonicalTwo p) (canonicalTwo p)

/-- The alternating sum of the three Hodge columns on a surface. -/
def hodgeEuler : ℤ :=
  surfaceEuler p (structureModule X) - surfaceEuler p p.relativeDifferentials +
    surfaceEuler p (canonicalTwo p)

/-- The canonical Euler defect, before any use of Serre duality. -/
def canonicalEulerDefect : ℤ := chi p (canonicalTwo p) - chi p (unit X)

/-- The linear coefficient of twice the line-bundle Hilbert polynomial. -/
def linearEuler (L : X.Modules) : ℤ :=
  2 * (chi p L - chi p (unit X)) - intersection p L L

variable [IsProper p] [Smooth p]

/-- The rank-two twist formula specialized to the tangent bundle.
This identity is entirely algebraic. -/
theorem tangent_rr (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    surfaceEuler p (tangentSheaf p) =
      2 * surfaceEuler p (structureModule X) + canonicalSquare p - hodgeEuler p -
        canonicalEulerDefect p := by
  letI := reduced p
  letI := cotangent_rank p eqd hd
  have hK : Line (canonicalTwo p) := det_line p.relativeDifferentials
  have a : chi p (tangentSheaf p) - chi p p.relativeDifferentials =
      chi p (dualSheaf (canonicalTwo p)) - chi p (canonicalTwo p) :=
    dual_chi p.relativeDifferentials p hd.le
  have b := self_intersection p hd.le hK
  unfold hodgeEuler canonicalSquare canonicalEulerDefect
  simp only [surface_chi p hd.le]
  change chi p (tangentSheaf p) = 2 * chi p (unit X) +
    intersection p (canonicalTwo p) (canonicalTwo p) -
      (chi p (unit X) - chi p p.relativeDifferentials + chi p (canonicalTwo p)) -
        (chi p (canonicalTwo p) - chi p (unit X))
  omega

/-- The two remaining terms for the BPSS tangent Euler identity, before
any comparison between algebraic and singular cohomology. -/
theorem bpss_difference (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (V : TopCat.{0}) :
    surfaceEuler p (tangentSheaf p) -
        (14 * surfaceEuler p (structureModule X) - 2 * euler4 V) =
      (canonicalSquare p + hodgeEuler p - 12 * surfaceEuler p (structureModule X)) +
        2 * (euler4 V - hodgeEuler p) - canonicalEulerDefect p := by
  rw [tangent_rr p eqd hd]
  ring

/-- The form consumed by both surface inputs to the compact Wahl formula. -/
theorem tangent_bpss_of_noether (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (V : TopCat.{0})
    (canonical : canonicalEulerDefect p = 0)
    (noether : canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X))
    (comparison : hodgeEuler p = euler4 V) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V := by
  have e := bpss_difference p eqd hd V
  omega

end QHD.StacksBridge.SurfaceRR
