import QHD.StacksBridge.LogAdjunction
import QHD.StacksBridge.CechBoundary
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.Basic
import StacksFrontier.AlgebraicGeometry.Reflexive.Basic
import Mathlib.RingTheory.Derivation.Basic

/-! # The tangent sheaf and its action on functions

Use the actual dual of the relative differentials. Evaluation on the
universal differential gives a derivation on every open, and the
restriction formula follows from naturality of the two sheaf maps.
No choice of an affine tangent frame is needed here.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.AffineDifferentials
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}

abbrev tangentSheaf (p : X ⟶ Spec (.of K)) : X.Modules :=
  dualSheaf p.relativeDifferentials

namespace OpenCech

/-- The prescribed field action is induced by the resolution map. -/
def sectionAlgebra (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (U : X.Opens) :
    Algebra K Γ(X,U) :=
  ((scalars X U).comp ((baseRingHom A f).comp ρ)).toAlgebra

def OverBase (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (U : X.Opens)
    [Algebra K Γ(X,U)] : Prop :=
  ∀ k : K, scalars X U (baseRingHom A f (ρ k)) = algebraMap K Γ(X,U) k

theorem sectionAlgebra_overBase (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (U : X.Opens) :
    letI : Algebra K Γ(X,U) := sectionAlgebra ρ f U
    OverBase ρ f U := fun _ => rfl

/-- Compatibility of two derivation-valued section maps with restriction. -/
def ActionRestricts {T : X.Modules} {U W : X.Opens}
    [Algebra K Γ(X,U)] [Algebra K Γ(X,W)] (h : W ≤ U)
    (a : Γ(T,U) →ₗ[Γ(X,U)] Derivation K Γ(X,U) Γ(X,U))
    (b : Γ(T,W) →ₗ[Γ(X,W)] Derivation K Γ(X,W) Γ(X,W)) : Prop :=
  ∀ v z, X.presheaf.map (homOfLE h).op (a v z) =
    b (res T h v) (X.presheaf.map (homOfLE h).op z)

namespace Tangent

theorem base_value (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (U : X.Opens) (k : K) :
    scalars X U ((resolutionOver ρ f).appTop ((Scheme.ΓSpecIso (.of K)).inv k)) =
      scalars X U (baseRingHom A f (ρ k)) := by
  have e : (Scheme.ΓSpecIso (.of K)).inv ≫ (resolutionOver ρ f).appTop =
      CommRingCat.ofHom ρ ≫ (Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop := by
    unfold resolutionOver
    rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
      Category.assoc]
  exact congrArg (fun g : CommRingCat.of K ⟶ Γ(X,⊤) => scalars X U (g k)) e

abbrev diff (p : X ⟶ Spec (.of K)) (U : X.Opens) (z : Γ(X,U)) :
    Γ(p.relativeDifferentials,U) := p.universalRelativeDerivation.d z

abbrev pair (p : X ⟶ Spec (.of K)) (U : X.Opens) (v : Γ(tangentSheaf p,U)) :
    Γ(p.relativeDifferentials,U) →ₗ[Γ(X,U)] Γ(X,U) :=
  (v.app (op (Over.mk (𝟙 U)))).hom

private theorem diff_constant (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {U : X.Opens} [Algebra K Γ(X,U)] (base : OverBase ρ f U) (k : K) :
    diff (resolutionOver ρ f) U (algebraMap K Γ(X,U) k) = 0 := by
  let p := resolutionOver ρ f
  have e : (p.appLE ⊤ U le_top).hom ((Scheme.ΓSpecIso (.of K)).inv k) =
      algebraMap K Γ(X,U) k := (base_value ρ f U k).trans (base k)
  exact (congrArg (diff p U) e.symm).trans
    (d_appLE_eq_zero p p.relativeDifferentials p.universalRelativeDerivation
      ⊤ U le_top ((Scheme.ΓSpecIso (.of K)).inv k))

private theorem evaluate_add (p : X ⟶ Spec (.of K)) (U : X.Opens)
    (v : Γ(tangentSheaf p,U)) (z w : Γ(X,U)) :
    pair p U v (diff p U (z+w)) = pair p U v (diff p U z) + pair p U v (diff p U w) :=
  (congrArg (pair p U v) (map_add (p.universalRelativeDerivation.d (X := op U)) z w)).trans
    ((pair p U v).map_add _ _)

private theorem evaluate_mul (p : X ⟶ Spec (.of K)) (U : X.Opens)
    (v : Γ(tangentSheaf p,U)) (z w : Γ(X,U)) :
    pair p U v (diff p U (z*w)) = z • pair p U v (diff p U w) +
      w • pair p U v (diff p U z) := by
  calc
    _ = pair p U v (z • diff p U w + w • diff p U z) :=
      congrArg (pair p U v) (p.universalRelativeDerivation.d_mul z w)
    _ = pair p U v (z • diff p U w) + pair p U v (w • diff p U z) :=
      (pair p U v).map_add _ _
    _ = _ := congrArg₂ (· + ·) ((pair p U v).map_smul z _) ((pair p U v).map_smul w _)

private def evaluate (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {U : X.Opens} [Algebra K Γ(X,U)] (base : OverBase ρ f U)
    (v : Γ(tangentSheaf (resolutionOver ρ f),U)) : Derivation K Γ(X,U) Γ(X,U) := by
  let p := resolutionOver ρ f
  let l : Γ(X,U) →ₗ[K] Γ(X,U) := {
    toFun := fun z => pair p U v (diff p U z)
    map_add' := evaluate_add p U v
    map_smul' := by
      intro k z
      let r := algebraMap K Γ(X,U) k
      change pair p U v (diff p U (k • z)) = k • pair p U v (diff p U z)
      have hs (x : Γ(X,U)) : k • x = r * x := Algebra.smul_def k x
      have hz : pair p U v (diff p U r) = 0 :=
        (congrArg (pair p U v) (diff_constant ρ f base k)).trans (map_zero _)
      calc
        _ = pair p U v (diff p U (r*z)) :=
          congrArg (fun x : Γ(X,U) => pair p U v (diff p U x)) (hs z)
        _ = r • pair p U v (diff p U z) + z • pair p U v (diff p U r) :=
          evaluate_mul p U v r z
        _ = r • pair p U v (diff p U z) + z • (0 : Γ(X,U)) :=
          congrArg (fun t : Γ(X,U) => r • pair p U v (diff p U z) + z • t) hz
        _ = r • pair p U v (diff p U z) + 0 :=
          congrArg (fun t : Γ(X,U) => r • pair p U v (diff p U z) + t) (smul_zero z)
        _ = r • pair p U v (diff p U z) := add_zero _
        _ = r * pair p U v (diff p U z) := smul_eq_mul _ _
        _ = _ := (hs _).symm }
  exact Derivation.mk' l (evaluate_mul p U v)

/-- Evaluation of actual tangent sections on actual differentials. -/
def action (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {U : X.Opens} [Algebra K Γ(X,U)] (base : OverBase ρ f U) :
    Γ(tangentSheaf (resolutionOver ρ f),U) →ₗ[Γ(X,U)] Derivation K Γ(X,U) Γ(X,U) where
  toFun := evaluate ρ f base
  map_add' v w := by
    apply Derivation.ext
    intro z
    rfl
  map_smul' r v := by
    apply Derivation.ext
    intro z
    let p := resolutionOver ρ f
    change pair p U (r • v) (diff p U z) = r • pair p U v (diff p U z)
    have e : X.presheaf.map (𝟙 (op U)) r = r :=
      congrArg (fun m : Γ(X,U) ⟶ Γ(X,U) => m r) (X.presheaf.map_id (op U))
    calc
      _ = (X.presheaf.map (𝟙 (op U)) r) * pair p U v (diff p U z) :=
        dualPairing_smul p.relativeDifferentials r v (Over.mk (𝟙 U)) (diff p U z)
      _ = r * pair p U v (diff p U z) :=
        congrArg (fun a : Γ(X,U) => a * pair p U v (diff p U z)) e
      _ = _ := (smul_eq_mul _ _).symm

theorem action_apply (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {U : X.Opens} [Algebra K Γ(X,U)] (base : OverBase ρ f U)
    (v : Γ(tangentSheaf (resolutionOver ρ f),U)) (z : Γ(X,U)) :
    action ρ f base v z = pair (resolutionOver ρ f) U v (diff (resolutionOver ρ f) U z) := rfl

/-- Restriction is compatible with evaluation because both the universal
relative differential and the section of the dual are natural. -/
theorem action_restricts (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {U W : X.Opens} [Algebra K Γ(X,U)] [Algebra K Γ(X,W)] (h : W ≤ U)
    (base : OverBase ρ f U) (base' : OverBase ρ f W) :
    ActionRestricts h (action ρ f base) (action ρ f base') := by
  intro v z
  let p := resolutionOver ρ f
  let F := p.relativeDifferentials
  let g : Over.mk (homOfLE h) ⟶ Over.mk (𝟙 U) :=
    Over.homMk (homOfLE h) (Subsingleton.elim _ _)
  have hd : diff p W (X.presheaf.map (homOfLE h).op z) = res F h (diff p U z) :=
    p.universalRelativeDerivation.d_map (homOfLE h).op z
  change X.presheaf.map (homOfLE h).op (dualPairing F v (Over.mk (𝟙 U)) (diff p U z)) =
    dualPairing F (res (tangentSheaf p) h v) (Over.mk (𝟙 W))
      (diff p W (X.presheaf.map (homOfLE h).op z))
  calc
    _ = dualPairing F v (Over.mk (homOfLE h)) (res F h (diff p U z)) :=
      (dualPairing_naturality F v g (diff p U z)).symm
    _ = dualPairing F v (Over.mk (homOfLE h))
        (diff p W (X.presheaf.map (homOfLE h).op z)) :=
      congrArg (dualPairing F v (Over.mk (homOfLE h))) hd.symm
    _ = _ := (dualPairing_map F h v (Over.mk (𝟙 W))
      (diff p W (X.presheaf.map (homOfLE h).op z))).symm

end Tangent
end OpenCech
end QHD.StacksBridge

#print axioms QHD.StacksBridge.OpenCech.Tangent.base_value
#print axioms QHD.StacksBridge.OpenCech.Tangent.action
#print axioms QHD.StacksBridge.OpenCech.Tangent.action_restricts
