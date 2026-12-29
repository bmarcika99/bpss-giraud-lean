import QHD.StacksBridge.NormalQuasicoherence
import QHD.StacksBridge.AffineArrowDescent

/-! # The descended derivative on the full intersection

Sections coming from the first affine suffice to compare the two
actions, by localization. Affine exactness then supplies simultaneous
lifts of normal sections on the intersection as well.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {T : X.Modules}

namespace NormalPresentation

variable [T.IsQuasicoherent] (P : NormalPresentation Y M T)

theorem on_overlap (x : Γ(T,P.opens.over)) :
    P.derivative.app P.opens.over x = P.overlap x := by
  let a := OpenAction.ofHom P.derivative P.opens.U
  obtain ⟨b,hb⟩ := OpenAction.extend (F := T) (G := normalSum Y M)
    (U := P.opens.over) P.affineOver P.overlap
  have c (z : Γ(T,P.opens.U)) :
      b.app P.opens.over le_rfl (res T P.opens.l z) =
        res (normalSum Y M) P.opens.l (a.app P.opens.U le_rfl z) :=
    (hb _).trans ((P.left_res z).symm.trans
      (congrArg (res (normalSum Y M) P.opens.l) (P.on_left z).symm))
  have e := a.agree b P.opens.affineU P.opens.l c P.opens.over le_rfl
  exact (congrArg (fun m : Γ(T,P.opens.over) ⟶ Γ(normalSum Y M,P.opens.over) => m x) e).trans
    (hb x)

theorem affine_kernel [P.logSheaf.IsCoherent] (U : X.affineOpens)
    (g : Γ(T,U.val) →ₗ[Γ(X,U.val)] Γ(normalSum Y M,U.val))
    (eq : ∀ x, P.derivative.app U.val x = g x) :
    Function.Surjective g ∧
    Function.Exact (ExactSections.onRing (kernel.ι P.derivative) U.val) g := by
  letI : P.logSheaf.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent P.logSheaf
  have onto : Function.Surjective (P.derivative.app U.val) :=
    lift_affine P.restriction.seq.exactness U.property
  constructor
  · intro y
    obtain ⟨x,hx⟩ := onto y
    exact ⟨x,(eq x).symm.trans hx⟩
  · intro x
    rw [← eq x]
    exact exact_app P.restriction.seq.exactness U.val x

end NormalPresentation
end QHD.StacksBridge.OpenCech
