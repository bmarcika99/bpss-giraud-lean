import StacksFrontier.AlgebraicGeometry.Cohomology.AffineCoverVanishing.Basic
import StacksFrontier.Topology.Sheaves.Cohomology.ModuleComparison.VanishingTransfer
import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.InjectiveSheavesRestrictOnto
import StacksFrontier.AlgebraicGeometry.FormalFunctions.IdealPowerQuotientCohomologyBound

/-!
# Sections on an affine pair

We use the Stacks vanishing theorem and the comparison between
module-valued and group-valued derived sections. The argument for
surjectivity is the degree-zero part of the one in
StacksFrontier/AlgebraicGeometry/AmpleH1Vanishing/SectionsEpi.lean.
Gluing uses the two-open sheaf condition, as in Stacks
RestrictionCoverShortExact. No comparison for a derived Čech complex
is needed. Stacks revision 0fda22615cc667db43a1f335ab21abba659c976e.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} {F G : X.Modules} {U V W : X.Opens}

structure Cover (X : Scheme.{u}) where
  U : X.Opens
  V : X.Opens
  affineU : IsAffineOpen U
  affineV : IsAffineOpen V
  covers : U ⊔ V = ⊤

abbrev res (F : X.Modules) (h : U ≤ V) : Γ(F, V) ⟶ Γ(F, U) :=
  F.presheaf.map (homOfLE h).op

theorem res_res (F : X.Modules) (h : U ≤ V) (k : V ≤ W) (x : Γ(F, W)) :
    res F h (res F k x) = res F (h.trans k) x :=
  (F.val.map_comp_apply (homOfLE k).op (homOfLE h).op x).symm

theorem app_res (φ : F ⟶ G) (h : U ≤ V) (x : Γ(F, V)) :
    φ.app U (res F h x) = res G h (φ.app V x) :=
  PresheafOfModules.naturality_apply φ.val (homOfLE h).op x

theorem comp_apply {H : X.Modules} (φ : F ⟶ G) (ψ : G ⟶ H) (x : Γ(F, U)) :
    (φ ≫ ψ).app U x = ψ.app U (φ.app U x) := rfl

private theorem sheaf (F : X.Modules) :
    TopCat.Presheaf.IsSheaf (X := X) (F.presheaf ⋙ forget AddCommGrpCat.{u}) :=
  (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{u}) _).mp F.isSheaf

theorem glue (F : X.Modules) (h : U ⊔ V = W) (a : Γ(F, U)) (b : Γ(F, V))
    (e : res F (inf_le_left : U ⊓ V ≤ U) a = res F (inf_le_right : U ⊓ V ≤ V) b) :
    ∃ c : Γ(F, W), res F (le_sup_left.trans (le_of_eq h)) c = a ∧
      res F (le_sup_right.trans (le_of_eq h)) c = b := by
  subst W
  have H := (Opens.mayerVietorisSquare U V).sheafCondition_of_sheaf
    ⟨F.presheaf ⋙ forget AddCommGrpCat.{u},sheaf F⟩
  exact ⟨H.glue a b e,H.map_f₂₄_op_glue a b e,H.map_f₃₄_op_glue a b e⟩

theorem unique (F : X.Modules) (h : U ⊔ V = W) (x y : Γ(F, W))
    (a : res F (le_sup_left.trans (le_of_eq h)) x = res F (le_sup_left.trans (le_of_eq h)) y)
    (b : res F (le_sup_right.trans (le_of_eq h)) x = res F (le_sup_right.trans (le_of_eq h)) y) :
    x = y := by
  subst W
  exact ((Opens.mayerVietorisSquare U V).sheafCondition_of_sheaf
    ⟨F.presheaf ⋙ forget AddCommGrpCat.{u},sheaf F⟩).ext a b

theorem extend_injective (I : X.Modules) [hI : Injective I] (h : U ≤ V) :
    Function.Surjective (res I h) := by
  let J : SheafOfModules.{u} X.ringCatSheaf := I
  letI : Injective J := hI
  exact Stacks.Cohomology.InjectiveRestriction.injective_restriction_surjective
    X.ringCatSheaf J h

abbrev ev (X : Scheme.{u}) (U : X.Opens) : X.Modules ⥤ ModuleCat.{u} Γ(X, U) :=
  SheafOfModules.evaluation X.ringCatSheaf (op U)

instance evAdditive (X : Scheme.{u}) (U : X.Opens) : (ev X U).Additive :=
  inferInstanceAs (SheafOfModules.evaluation X.ringCatSheaf (op U)).Additive

instance evLeftExact (X : Scheme.{u}) (U : X.Opens) : PreservesFiniteLimits (ev X U) :=
  inferInstanceAs (PreservesFiniteLimits (SheafOfModules.evaluation X.ringCatSheaf (op U)))

theorem inj_app (φ : F ⟶ G) [Mono φ] (U : X.Opens) : Function.Injective (φ.app U) := by
  exact (ModuleCat.mono_iff_injective ((ev X U).map φ)).mp inferInstance

theorem exact_app {S : ShortComplex X.Modules} (h : S.ShortExact) (U : X.Opens) :
    Function.Exact (S.f.app U) (S.g.app U) := by
  haveI : Mono S.f := h.mono_f
  exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map (ev X U))).mp
    (h.exact.map_of_mono_of_preservesKernel (ev X U) inferInstance inferInstance)

attribute [local instance] HasDerivedCategory.standard

theorem lift_affine {S : ShortComplex X.Modules} (h : S.ShortExact)
    [S.X₁.IsQuasicoherent] (hU : IsAffineOpen U) : Function.Surjective (S.g.app U) := by
  let L := ev X U
  have hz : IsZero ((L.rightDerived 1).obj S.X₁) :=
    (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      X.ringCatSheaf U 1 S.X₁).mpr
      (Stacks.Cohomology.Cech.isZero_hgroup_of_isAffineOpen X S.X₁ U hU 1 (by decide))
  let E := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  have hd : E.δ h 0 = 0 := (show IsZero ((E.functor 1).obj S.X₁) from hz).eq_of_tgt _ _
  haveI : Epi ((L.rightDerived 0).map S.g) :=
    (ShortComplex.exact_iff_epi _ hd).mp (E.exact_δ₁ h 0)
  have he : Epi (L.map S.g) := by
    rw [← NatIso.naturality_1 L.rightDerivedZeroIsoSelf S.g]
    infer_instance
  exact (ModuleCat.epi_iff_surjective (L.map S.g)).mp he

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.glue
#print axioms QHD.StacksBridge.OpenCech.unique
#print axioms QHD.StacksBridge.OpenCech.extend_injective
#print axioms QHD.StacksBridge.OpenCech.lift_affine
