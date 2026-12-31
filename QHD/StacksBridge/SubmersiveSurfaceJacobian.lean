import QHD.StacksBridge.SurfaceJacobianLinear
import QHD.StacksBridge.AnalyticJacobianChart
import Mathlib.RingTheory.Extension.Presentation.Submersive

/-! # The complex Jacobian of a submersive presentation

The determinant of the selected minor evaluates to the image of the
algebraic Jacobian. Its invertibility leaves two coordinates free.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 330000

variable {S : Scheme.{0}} (b : complexSpec ⟶ S) {ι σ : Type} [Fintype σ]

theorem equations_fderiv_coordinate [Fintype ι] [DecidableEq ι]
    (Q : σ → MvPolynomial ι Γ(S,⊤))
    (z : ι → ℂ) (i : ι) (k : σ) :
    fderiv ℂ (equations b Q) z (coordinateVector i) k =
      polynomialValue b (MvPolynomial.pderiv i (Q k)) z := by
  have hd : DifferentiableAt ℂ (equations b Q) z :=
    differentiableAt_pi.mpr fun r => polynomialValue_differentiable b (Q r) z
  have e := congrArg (fun L : (ι → ℂ) →L[ℂ] ℂ => L (coordinateVector i))
    (fderiv_apply hd k)
  exact e.symm.trans (polynomialValue_fderiv_coordinate b (Q k) z i)

theorem augmented_fderiv [Fintype ι] (Q : σ → MvPolynomial ι Γ(S,⊤)) (i j : ι) (z v : ι → ℂ) :
    fderiv ℂ (fun w => (projectPair i j w, equations b Q w)) z v =
      ((v i, v j), fderiv ℂ (equations b Q) z v) := by
  have hi := differentiableAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) i z
  have hj := differentiableAt_apply (𝕜 := ℂ) (F' := fun _ : ι => ℂ) j z
  have hπ : DifferentiableAt ℂ (projectPair i j) z := hi.prodMk hj
  have he : DifferentiableAt ℂ (equations b Q) z :=
    differentiableAt_pi.mpr fun k => polynomialValue_differentiable b (Q k) z
  have hp : fderiv ℂ (projectPair i j) z v = (v i, v j) := by
    unfold projectPair
    rw [hi.fderiv_prodMk hj]
    exact Prod.ext (coordinate_fderiv i z v) (coordinate_fderiv j z v)
  rw [hπ.fderiv_prodMk he]
  exact Prod.ext hp rfl

section Submersive

variable [DecidableEq σ] {B : Type} [CommRing B] [Algebra Γ(S,⊤) B]
  (P : Algebra.SubmersivePresentation Γ(S,⊤) B ι σ)
  (z : ι → ℂ) (ψ : B →+* ℂ)
  (he : ∀ F : MvPolynomial ι Γ(S,⊤),
    ψ (MvPolynomial.aeval P.val F) = polynomialValue b F z)

include he in
theorem evaluated_minor_unit :
    IsUnit ((MvPolynomial.eval₂Hom (constants b) z).mapMatrix P.jacobiMatrix).det := by
  have h : IsUnit (ψ P.jacobian) := P.jacobian_isUnit.map ψ
  rw [P.jacobian_eq_jacobiMatrix_det, P.algebraMap_apply, he] at h
  unfold polynomialValue at h
  rw [RingHom.map_det] at h
  exact h

include he in
theorem submersive_surface_jacobian [Fintype ι] [DecidableEq ι]
    (hd : P.dimension = 2) (i j : ι)
    (cover : ∀ l : ι, l ∈ Set.range P.map ∨ l = i ∨ l = j) :
    Function.Bijective (fderiv ℂ
      (fun w => (projectPair i j w, equations b P.relation w)) z) := by
  let ev := MvPolynomial.eval₂Hom (constants b) z
  let L := fderiv ℂ (equations b P.relation) z
  have hm (r k : σ) :
      L (coordinateVector (P.map r)) k = (ev.mapMatrix P.jacobiMatrix) r k := by
    change fderiv ℂ (equations b P.relation) z (coordinateVector (P.map r)) k =
      ev (P.jacobiMatrix r k)
    rw [equations_fderiv_coordinate, P.jacobiMatrix_apply] <;> rfl
  exact augmented_bijective P.map P.map_inj hd i j cover L (ev.mapMatrix P.jacobiMatrix)
    (evaluated_minor_unit b P z ψ he) hm
    (fderiv ℂ (fun w => (projectPair i j w, equations b P.relation w)) z)
    (augmented_fderiv b P.relation i j z)

end Submersive

end QHD.StacksBridge.Analytification
