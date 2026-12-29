import QHD.StacksBridge.ReducedPairing
import QHD.StacksBridge.AffineArrowDescent
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHom
import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleInternalHom

/-! # Evaluation of a tensor isomorphism on an affine open

First evaluate on the slice over the open. Quasi-coherence makes this
evaluation bijective on affines. Naturality holds on all opens and
does not involve any local equation of the divisor.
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

namespace LinePairing

variable {X : Scheme.{u}} {U W : X.Opens} {F G L : X.Modules}

abbrev Sections (F G : X.Modules) (U : X.Opens) :=
  internalHomObj X.presheaf F.val G.val U

def evaluate (F G : X.Modules) (U : X.Opens) :
    Sections F G U →ₗ[Γ(X,U)] (Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U)) where
  toFun t := (t.app (op (Over.mk (𝟙 U)))).hom
  map_add' _ _ := by apply LinearMap.ext; intro x; rfl
  map_smul' c t := by
    apply LinearMap.ext
    intro x
    exact Stacks.SheafOfModules.evalSection_smul_left X.presheaf F.val G.val (op U) c t x

private def sliceAction (t : Sections F G U) : OpenAction F G U where
  app V h := AddCommGrpCat.ofHom
    (t.app (op (Over.mk (homOfLE h)))).hom.toAddMonoidHom
  linear V h r x := map_smul (t.app (op (Over.mk (homOfLE h)))).hom r x
  natural h k x := PresheafOfModules.naturality_apply t
    (Over.homMk (homOfLE k) (Subsingleton.elim _ _) :
      Over.mk (homOfLE (k.trans h)) ⟶ Over.mk (homOfLE h)).op x

private def sliceSection (a : OpenAction F G U) : Sections F G U :=
  PresheafOfModules.homMk
    (M₁ := (restrFun X.presheaf U).obj F.val)
    (M₂ := (restrFun X.presheaf U).obj G.val)
    { app := fun W => a.app W.unop.left (leOfHom W.unop.hom)
      naturality := by
        intro W Z g
        ext x
        exact a.natural (leOfHom W.unop.hom) (leOfHom g.unop.left) x }
    (fun W r x => a.linear W.unop.left (leOfHom W.unop.hom) r x)

theorem evaluate_bijective (F G : X.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]
    (hu : IsAffineOpen U) : Function.Bijective (evaluate F G U) := by
  constructor
  · intro v w h
    let a := sliceAction (F := F) (G := G) (U := U) v
    let b := sliceAction (F := F) (G := G) (U := U) w
    have e : ∀ x, a.app U le_rfl x = b.app U le_rfl x := by
      intro x
      exact congrArg (fun m : Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U) => m x) h
    refine PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    exact congrArg (fun m : Γ(F,W.unop.left) ⟶ Γ(G,W.unop.left) => m x)
      (a.determined b hu e W.unop.left (leOfHom W.unop.hom))
  · intro m
    obtain ⟨a,ha⟩ := OpenAction.extend (F := F) (G := G) hu m
    exact ⟨sliceSection a,LinearMap.ext ha⟩

open Stacks.SheafOfModules.Invertible

variable (inv : InvertibleLine F) (ev : Reduced.tensor L F ≅ G)

def curry (U : X.Opens) : Γ(L,U) ≃ₗ[Γ(X,U)] Sections F G U :=
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F := inv
  tensorCurryLinearEquiv X.presheaf X.ringCatIsSheaf F L G ev U

def pair (U : X.Opens) : Γ(L,U) →ₗ[Γ(X,U)] (Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U)) :=
  (evaluate F G U).comp (curry inv ev U).toLinearMap

theorem pair_res (h : W ≤ U) (s : Γ(L,U)) (t : Γ(F,U)) :
    pair inv ev W (res L h s) (res F h t) = res G h (pair inv ev U s t) := by
  letI : AlgebraicGeometry.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F := inv
  have hc : curry inv ev W (res L h s) =
      (internalHom X.presheaf F.val G.val).map (homOfLE h).op (curry inv ev U s) :=
    tensorCurryLinearEquiv_natural X.presheaf X.ringCatIsSheaf F L G ev (homOfLE h).op s
  change evaluate F G W (curry inv ev W (res L h s)) _ = _
  rw [hc]
  exact Stacks.SheafOfModules.evalSection_naturality X.presheaf F.val G.val (homOfLE h).op
    (curry inv ev U s) t

def affine [F.IsQuasicoherent] [G.IsQuasicoherent] (hu : IsAffineOpen U) :
    Γ(L,U) ≃ₗ[Γ(X,U)] (Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U)) :=
  LinearEquiv.ofBijective (pair inv ev U)
    ((evaluate_bijective F G hu).comp (curry inv ev U).bijective)

end LinePairing
end QHD.StacksBridge.OpenCech
