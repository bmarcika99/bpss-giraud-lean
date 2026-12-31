import QHD.StacksBridge.AnalyticAffineGerms
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! # The differential of a polynomial in complex affine coordinates

The coefficients are evaluated at the specified complex point of the base.
Differentiating in one coordinate commutes with this evaluation.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 260000

variable {ι : Type} [Fintype ι]

def coordinateVector [DecidableEq ι] (i j : ι) : ℂ := if j = i then 1 else 0

theorem coordinate_fderiv (i : ι) (z v : ι → ℂ) :
    fderiv ℂ (fun y : ι → ℂ => y i) z v = v i := by
  rw [(hasFDerivAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) i z).fderiv] <;> rfl

variable {S : Scheme.{0}} (b : complexSpec ⟶ S)

theorem polynomialValue_differentiable (P : MvPolynomial ι Γ(S,⊤)) :
    Differentiable ℂ (polynomialValue b P) :=
  (polynomialValue_smooth b P).differentiable (ne_of_beq_false rfl)

theorem polynomialValue_fderiv_coordinate [DecidableEq ι] (P : MvPolynomial ι Γ(S,⊤))
    (z : ι → ℂ) (i : ι) :
    fderiv ℂ (polynomialValue b P) z (coordinateVector i) =
      polynomialValue b (MvPolynomial.pderiv i P) z := by
  let ev := MvPolynomial.eval₂Hom (constants b) z
  change fderiv ℂ (polynomialValue b P) z (coordinateVector i) = ev (MvPolynomial.pderiv i P)
  induction P using MvPolynomial.induction_on with
  | C r =>
    have e : polynomialValue b (MvPolynomial.C r : MvPolynomial ι Γ(S,⊤)) =
        fun _ => constants b r := funext fun _ => MvPolynomial.eval₂Hom_C _ _ _
    rw [e, fderiv_const_apply, MvPolynomial.pderiv_C, map_zero] <;> rfl
  | add P Q hp hq =>
    have e : polynomialValue b (P + Q) = fun w =>
        polynomialValue b P w + polynomialValue b Q w :=
      funext fun w => map_add (MvPolynomial.eval₂Hom (constants b) w) P Q
    rw [e, fderiv_fun_add (polynomialValue_differentiable b P z)
      (polynomialValue_differentiable b Q z)]
    change fderiv ℂ (polynomialValue b P) z (coordinateVector i) +
      fderiv ℂ (polynomialValue b Q) z (coordinateVector i) = _
    simp only [hp, hq, map_add]
  | mul_X P j hp =>
    have e : polynomialValue b (P * MvPolynomial.X j) = fun w =>
        polynomialValue b P w * w j := by
      funext w
      unfold polynomialValue
      rw [map_mul, MvPolynomial.eval₂Hom_X']
    have hx : ev (MvPolynomial.X j) = z j := MvPolynomial.eval₂Hom_X' _ _ _
    have hd : ev (MvPolynomial.pderiv i (MvPolynomial.X j)) = coordinateVector i j := by
      by_cases h : j = i
      · subst j
        rw [MvPolynomial.pderiv_X_self, map_one, coordinateVector, if_pos rfl]
      · rw [MvPolynomial.pderiv_X_of_ne h, map_zero, coordinateVector, if_neg h]
    rw [e, fderiv_fun_mul (polynomialValue_differentiable b P z)
      (differentiableAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) j z)]
    change ev P * fderiv ℂ (fun w : ι → ℂ => w j) z (coordinateVector i) +
      z j * fderiv ℂ (polynomialValue b P) z (coordinateVector i) = _
    rw [coordinate_fderiv, hp, MvPolynomial.pderiv_mul, map_add ev, map_mul ev, map_mul ev,
      hx, hd, add_comm, mul_comm (z j)]

end QHD.StacksBridge.Analytification
