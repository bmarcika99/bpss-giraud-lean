import QHD.StacksBridge.RationalPair

/-! # Restriction and descent in degree zero

Transport the two-open sheaf condition through the natural isomorphism
from derived sections in degree zero. Retain the scalar action from the
base throughout, including on the intersection. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.AffineBase Stacks.Cohomology.FormalFunctions

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    {F G : X.Modules} {U V : X.Opens}

abbrev globalSpace (F : X.Modules) : ModuleCat.{u} K :=
  (ModuleCat.restrictScalars ρ).obj
    ((ModuleCat.restrictScalars (baseRingHom A f)).obj ((sectionsModuleFunctor X).obj F))

def atZero (F : X.Modules) : fieldH ρ f 0 F ≃ₗ[K] globalSpace ρ f F :=
  ((ModuleCat.restrictScalars ρ).mapIso
    ((ModuleCat.restrictScalars (baseRingHom A f)).mapIso
      ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.app F))).toLinearEquiv

theorem atZero_map (φ : F ⟶ G) (x : fieldH ρ f 0 F) :
    atZero ρ f G (fieldMap ρ f 0 φ x) = φ.app ⊤ (atZero ρ f F x) := by
  change ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.hom.app G).hom
      ((((sectionsModuleFunctor X).rightDerived 0).map φ).hom x) =
    φ.app ⊤ (((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.hom.app F).hom x)
  exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
    ((sectionsModuleFunctor X).rightDerivedZeroIsoSelf.hom.naturality φ)) x

def atOpen (F : X.Modules) (U : X.Opens) :
    fieldH ρ f 0 F →ₗ[K] fieldSections ρ f F U where
  toFun x := res F (le_top : U ≤ ⊤) (atZero ρ f F x)
  map_add' x y := by
    rw [map_add]
    exact map_add (res F (le_top : U ≤ ⊤)).hom _ _
  map_smul' k x := by
    rw [map_smul]
    exact F.map_smul (homOfLE (le_top : U ≤ ⊤)) (baseRingHom A f (ρ k)) (atZero ρ f F x)

theorem atOpen_map (U : X.Opens) (φ : F ⟶ G) (x : fieldH ρ f 0 F) :
    atOpen ρ f G U (fieldMap ρ f 0 φ x) = sectionMap ρ f U φ (atOpen ρ f F U x) := by
  change res G (le_top : U ≤ ⊤) (atZero ρ f G (fieldMap ρ f 0 φ x)) =
    φ.app U (res F (le_top : U ≤ ⊤) (atZero ρ f F x))
  rw [atZero_map,app_res]

theorem atOpen_res (F : X.Modules) (h : U ≤ V) (x : fieldH ρ f 0 F) :
    restrict ρ f F h (atOpen ρ f F V x) = atOpen ρ f F U x :=
  res_res F h le_top (atZero ρ f F x)

variable {ρ f}

theorem Cover.joint (B : Cover X) {x y : fieldH ρ f 0 F}
    (hu : atOpen ρ f F B.U x = atOpen ρ f F B.U y)
    (hv : atOpen ρ f F B.V x = atOpen ρ f F B.V y) : x = y :=
  (atZero ρ f F).injective (unique F B.covers _ _ hu hv)

theorem Cover.descend (B : Cover X)
    (x : fieldSections ρ f F B.U) (y : fieldSections ρ f F B.V)
    (e : restrict ρ f F B.l x = restrict ρ f F B.r y) :
    ∃ z : fieldH ρ f 0 F, atOpen ρ f F B.U z = x ∧ atOpen ρ f F B.V z = y := by
  obtain ⟨z,hu,hv⟩ := glue F B.covers x y e
  refine ⟨(atZero ρ f F).symm z,?_⟩
  change res F (le_top : B.U ≤ ⊤) (atZero ρ f F ((atZero ρ f F).symm z)) = x ∧
    res F (le_top : B.V ≤ ⊤) (atZero ρ f F ((atZero ρ f F).symm z)) = y
  rw [LinearEquiv.apply_symm_apply]
  exact ⟨hu,hv⟩

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.atOpen_map
#print axioms QHD.StacksBridge.OpenCech.Cover.joint
#print axioms QHD.StacksBridge.OpenCech.Cover.descend
