import QHD.StacksBridge.AffineDifferentials
import QHD.StacksBridge.AffineArrowDescent
import StacksFrontier.AlgebraicGeometry.Reflexive.Basic

/-! # The tangent action is bijective on affines

A homomorphism on sections extends to the slice by affine descent.
Conversely, restriction to the terminal object of that slice detects
equality, since the source and target sheaves are quasi-coherent.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.OpenCech.Tangent

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}} {U : X.Opens}

open Stacks.AlgebraicGeometry.ReflexiveModules

variable {F : X.Modules}

private def dualAction (t : Γ(dualSheaf F,U)) : OpenAction F (structureModule X) U where
  app V h := AddCommGrpCat.ofHom
    (t.app (op (Over.mk (homOfLE h)))).hom.toAddMonoidHom
  linear V h r x := map_smul (t.app (op (Over.mk (homOfLE h)))).hom r x
  natural h k x := dualPairing_naturality F t
    (Over.homMk (homOfLE k) (Subsingleton.elim _ _) :
      Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h)) x

private def dualSection (a : OpenAction F (structureModule X) U) : Γ(dualSheaf F,U) :=
  PresheafOfModules.homMk
    (M₁ := (restrFun X.presheaf U).obj F.val)
    (M₂ := (restrFun X.presheaf U).obj (structureModule X).val)
    { app := fun W => a.app W.unop.left (leOfHom W.unop.hom)
      naturality := by
        intro W Z g
        ext x
        exact a.natural (leOfHom W.unop.hom) (leOfHom g.unop.left) x }
    (fun W r x => a.linear W.unop.left (leOfHom W.unop.hom) r x)

variable [(structureModule X).IsCoherent]

theorem pair_bijective (p : X ⟶ Spec (.of K)) [p.relativeDifferentials.IsQuasicoherent]
    (hu : IsAffineOpen U) :
    Function.Bijective (pair p U) := by
  letI : (structureModule X).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent (structureModule X)
  constructor
  · intro v w h
    let a := dualAction (F := p.relativeDifferentials) (U := U) v
    let b := dualAction (F := p.relativeDifferentials) (U := U) w
    have e : ∀ x, a.app U le_rfl x = b.app U le_rfl x := by
      intro x
      exact congrArg (fun m : Γ(p.relativeDifferentials,U) →ₗ[Γ(X,U)] Γ(X,U) => m x) h
    refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun m : Γ(p.relativeDifferentials,W.unop.left) ⟶
        Γ(structureModule X,W.unop.left) => m x)
      (a.determined b hu e W.unop.left (leOfHom W.unop.hom))
  · intro m
    obtain ⟨a,ha⟩ := OpenAction.extend (F := p.relativeDifferentials)
      (G := structureModule X) hu m
    exact ⟨dualSection a,LinearMap.ext ha⟩

theorem action_bijective (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    [(resolutionOver ρ f).relativeDifferentials.IsQuasicoherent]
    [Algebra K Γ(X,U)] (base : OverBase ρ f U) (hu : IsAffineOpen U) :
    Function.Bijective (action ρ f base) := by
  let p := resolutionOver ρ f
  obtain ⟨e,he⟩ := affine_differentials ρ f base hu
  obtain ⟨inj,onto⟩ := pair_bijective (resolutionOver ρ f) hu
  constructor
  · intro v w h
    have g : (pair p U v).comp e.toLinearMap = (pair p U w).comp e.toLinearMap := by
      apply Derivation.liftKaehlerDifferential_unique
      apply Derivation.ext
      intro z
      change pair p U v (e (KaehlerDifferential.D K Γ(X,U) z)) =
        pair p U w (e (KaehlerDifferential.D K Γ(X,U) z))
      rw [he]
      exact Derivation.congr_fun h z
    apply inj
    apply LinearMap.ext
    intro x
    obtain ⟨y,rfl⟩ := e.surjective x
    exact LinearMap.congr_fun g y
  · intro δ
    obtain ⟨v,hv⟩ := onto (δ.liftKaehlerDifferential.comp e.symm.toLinearMap)
    refine ⟨v,Derivation.ext fun z => ?_⟩
    change pair p U v (diff (resolutionOver ρ f) U z) = δ z
    rw [hv,LinearMap.comp_apply,← he]
    change δ.liftKaehlerDifferential (e.symm (e (KaehlerDifferential.D K Γ(X,U) z))) = δ z
    rw [e.symm_apply_apply,
      Derivation.liftKaehlerDifferential_comp_D]

end QHD.StacksBridge.OpenCech.Tangent
