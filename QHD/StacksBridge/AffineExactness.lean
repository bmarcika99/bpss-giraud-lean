import QHD.StacksBridge.AffineArrowDescent
import StacksFrontier.AlgebraicGeometry.Scheme.Points.ModuleStalkSpecialization
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import Mathlib.Algebra.Module.LocalizedModule.Exact

/-! # Check short exactness on two affine rings

The stalk maps on abelian groups are the localizations of the maps on
sections. We use the section ring for this calculation, so there is no
need to identify the two presentations of the stalk of the ring sheaf.
The Stacks stalkwise criterion then gives exactness in X.Modules. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.ModuleStalkSpecialization

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G T : X.Modules} {U : X.Opens} {x : X}

/-- All three conditions use the actual maps of abelian groups. -/
def ExactSections (a : F ⟶ G) (b : G ⟶ T) (U : X.Opens) : Prop :=
  Function.Injective (a.app U) ∧ Function.Exact (a.app U) (b.app U) ∧
    Function.Surjective (b.app U)

namespace ExactSections

abbrev onRing (a : F ⟶ G) (U : X.Opens) : Γ(F,U) →ₗ[Γ(X,U)] Γ(G,U) :=
  (a.val.app (op U)).hom

abbrev onGerms (a : F ⟶ G) (x : X) : F.presheaf.stalk x ⟶ G.presheaf.stalk x :=
  (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map a.mapPresheaf

theorem onGerms_apply (a : F ⟶ G) (hx : x ∈ U) (s : Γ(F,U)) :
    onGerms a x (F.presheaf.germ U x hx s) = G.presheaf.germ U x hx (a.app U s) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx a.mapPresheaf s

private theorem scale (a : F ⟶ G) (hx : x ∈ U)
    (r : Γ(X,U)) (m : F.presheaf.stalk x) :
    letI := sectionsStalkModule F hx
    letI := sectionsStalkModule G hx
    onGerms a x (r • m) = r • onGerms a x m := by
  letI := stalkModule F x
  letI := stalkModule G x
  change onGerms a x (X.presheaf.germ U x hx r • m) =
    X.presheaf.germ U x hx r • onGerms a x m
  obtain ⟨V,h,hv,s,hs⟩ := F.presheaf.exists_le_germ_eq m hx
  have hr : X.presheaf.germ V x hv (X.presheaf.map (homOfLE h).op r) =
      X.presheaf.germ U x hx r := X.presheaf.germ_res_apply _ _ _ _
  rw [← hs,← hr,← germ_smul F hv,onGerms_apply,onGerms_apply,
    Scheme.Modules.Hom.app_smul,germ_smul G hv]

def stalkOver (a : F ⟶ G) (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    letI := sectionsStalkModule G hx
    F.presheaf.stalk x →ₗ[Γ(X,U)] G.presheaf.stalk x :=
  letI := sectionsStalkModule F hx
  letI := sectionsStalkModule G hx
  { toFun := onGerms a x
    map_add' := map_add _
    map_smul' := scale a hx }

theorem localized [F.IsQuasicoherent] [G.IsQuasicoherent]
    (a : F ⟶ G) (hU : IsAffineOpen U) (hx : x ∈ U) :
    letI := sectionsStalkModule F hx
    letI := sectionsStalkModule G hx
    letI := isLocalizedModule_germₗ F hU hx
    letI := isLocalizedModule_germₗ G hU hx
    stalkOver a hx = IsLocalizedModule.map
      (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl (germₗ F hx) (germₗ G hx) (onRing a U) := by
  letI := sectionsStalkModule F hx
  letI := sectionsStalkModule G hx
  letI := isLocalizedModule_germₗ F hU hx
  letI := isLocalizedModule_germₗ G hU hx
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  apply IsLocalizedModule.linearMap_ext p (germₗ F hx) (germₗ G hx)
  rw [IsLocalizedModule.map_comp]
  exact LinearMap.ext (fun s => onGerms_apply a hx s)

theorem germs [F.IsQuasicoherent] [G.IsQuasicoherent] [T.IsQuasicoherent]
    {a : F ⟶ G} {b : G ⟶ T} (e : ExactSections a b U)
    (hU : IsAffineOpen U) (hx : x ∈ U) :
    Function.Injective (onGerms a x) ∧ Function.Exact (onGerms a x) (onGerms b x) ∧
      Function.Surjective (onGerms b x) := by
  letI := sectionsStalkModule F hx
  letI := sectionsStalkModule G hx
  letI := sectionsStalkModule T hx
  letI := isLocalizedModule_germₗ F hU hx
  letI := isLocalizedModule_germₗ G hU hx
  letI := isLocalizedModule_germₗ T hU hx
  let p := (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
  change Function.Injective (stalkOver a hx) ∧
    Function.Exact (stalkOver a hx) (stalkOver b hx) ∧ Function.Surjective (stalkOver b hx)
  rw [localized a hU hx,localized b hU hx]
  exact ⟨IsLocalizedModule.map_injective p (germₗ F hx) (germₗ G hx) (onRing a U) e.1,
    IsLocalizedModule.map_exact p (germₗ F hx) (germₗ G hx) (germₗ T hx)
      (onRing a U) (onRing b U) e.2.1,
    IsLocalizedModule.map_surjective p (germₗ G hx) (germₗ T hx) (onRing b U) e.2.2⟩

end ExactSections

namespace Cover

variable (C : Cover X) [F.IsQuasicoherent] [G.IsQuasicoherent] [T.IsQuasicoherent]
    {a : F ⟶ G} {b : G ⟶ T}

theorem composite_zero (l : ExactSections a b C.U) (r : ExactSections a b C.V) :
    a ≫ b = 0 := by
  apply C.hom_ext
  · intro y
    exact (l.2.1 (a.app C.U y)).mpr ⟨y,rfl⟩
  · intro y
    exact (r.2.1 (a.app C.V y)).mpr ⟨y,rfl⟩

theorem short_exact (l : ExactSections a b C.U) (r : ExactSections a b C.V)
    (h : a ≫ b = 0) : (ShortComplex.mk a b h).ShortExact := by
  let D : ShortComplex (_root_.SheafOfModules.{u} X.ringCatSheaf) :=
    ShortComplex.mk (C := X.Modules) a b h
  change D.ShortExact
  apply (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact D).mpr
  intro x
  have hx : x ∈ C.U ∨ x ∈ C.V := by
    change x ∈ C.U ⊔ C.V
    rw [C.covers]
    trivial
  have e := hx.elim (fun h => l.germs C.affineU h) (fun h => r.germs C.affineV h)
  exact ModuleCat.shortComplex_shortExact _ e.2.1 e.1 e.2.2

end Cover
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.ExactSections.localized
#print axioms QHD.StacksBridge.OpenCech.ExactSections.germs
#print axioms QHD.StacksBridge.OpenCech.Cover.short_exact
