import QHD.StacksBridge.HyperplaneCoordinates
import StacksFrontier.AlgebraicGeometry.Pullback.AffineOpens
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.AmpleTwistingSheaf

/-! # Affine chart generators from a closed projective embedding -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct
open Stacks.AmpleProjectiveImmersion Stacks.SectionsToProjectiveSpace
open Stacks.TwistPullbackPinned Stacks.ProjGlobalSectionsAppTop

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

variable {S Y X : Scheme.{u}} [IsAffine S]

/-- On a product with an affine base the functions from the base and
the sections on the affine chart of the second factor generate. -/
theorem affine_product_generators (V : Y.Opens) (hV : IsAffineOpen V)
    (T : Subring Γ(pullback (terminal.from S) (terminal.from Y),
      (pullback.snd (terminal.from S) (terminal.from Y)) ⁻¹ᵁ V))
    (l : ∀ a, (pullback.fst (terminal.from S) (terminal.from Y)).appLE ⊤
      ((pullback.snd (terminal.from S) (terminal.from Y)) ⁻¹ᵁ V) le_top a ∈ T)
    (r : ∀ a, (pullback.snd (terminal.from S) (terminal.from Y)).app V a ∈ T) : T = ⊤ := by
  let f := pullback.fst (terminal.from S) (terminal.from Y)
  let g := pullback.snd (terminal.from S) (terminal.from Y)
  have he : g ⁻¹ᵁ V = f ⁻¹ᵁ ⊤ ⊓ g ⁻¹ᵁ V := by
    rw [Scheme.Hom.preimage_top]
    exact (inf_eq_right.mpr le_top).symm
  have h := isPushout_appLE_of_isPullback (IsPullback.of_hasPullback
    (terminal.from S) (terminal.from Y)) (isAffineOpen_top _) (isAffineOpen_top S)
    le_top hV le_top he
  apply top_unique
  rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout h]
  refine Subring.closure_le.mpr ?_
  rintro _ (⟨a,rfl⟩ | ⟨a,rfl⟩)
  · exact l a
  · have e : g.appLE V (g ⁻¹ᵁ V) le_rfl = g.app V := g.appLE_eq_app
    change g.appLE V (g ⁻¹ᵁ V) le_rfl a ∈ T
    rw [e]
    exact r a

variable {n : ℕ} (i : X ⟶ projectiveSpaceOver n S) [IsClosedImmersion i]

abbrev integralProjection := i ≫ projectiveSpaceOver.toIntegralAtUniverse n S

theorem standard_preimage_affine (j : Fin (n + 1)) :
    IsAffineOpen ((integralProjection i) ⁻¹ᵁ integralChart j) := by
  exact ((integralChart_affine j).preimage (projectiveSpaceOver.toIntegralAtUniverse n S)).preimage i

theorem standard_preimage_generators (j : Fin (n + 1)) (W : X.Opens)
    (e : W = (integralProjection i) ⁻¹ᵁ integralChart j) (T : Subring Γ(X,W))
    (l : ∀ a, (i ≫ (projectiveSpaceOver n S ↘ S)).appLE ⊤ W le_top a ∈ T)
    (r : ∀ a, (integralProjection i).appLE (integralChart j) W e.le a ∈ T) : T = ⊤ := by
  subst W
  let V := (projectiveSpaceOver.toIntegralAtUniverse n S) ⁻¹ᵁ integralChart j
  have hv : IsAffineOpen V :=
    (integralChart_affine j).preimage (projectiveSpaceOver.toIntegralAtUniverse n S)
  have top : T.comap (i.app V).hom = ⊤ := by
    refine affine_product_generators (S := S) (integralChart j) (integralChart_affine j) _ ?_ ?_
    · intro a
      have h : (projectiveSpaceOver n S ↘ S).appLE ⊤ V le_top ≫ i.app V =
          (i ≫ (projectiveSpaceOver n S ↘ S)).appLE ⊤ (i ⁻¹ᵁ V) le_top := by
        rw [i.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      exact (show ((projectiveSpaceOver n S ↘ S).appLE ⊤ V le_top ≫ i.app V) a ∈ T
        by rw [h]; exact l a)
    · intro a
      have h : (projectiveSpaceOver.toIntegralAtUniverse n S).app (integralChart j) ≫ i.app V =
          (integralProjection i).appLE (integralChart j)
            ((integralProjection i) ⁻¹ᵁ integralChart j) le_rfl :=
        (Scheme.Hom.comp_app i (projectiveSpaceOver.toIntegralAtUniverse n S)
          (integralChart j)).symm.trans
          (Scheme.Hom.appLE_eq_app (f := integralProjection i) (U := integralChart j)).symm
      exact (congrArg (fun z : Γ(X, (integralProjection i) ⁻¹ᵁ integralChart j) => z ∈ T)
        (ConcreteCategory.congr_hom h a)).mpr (r a)
  apply top_unique
  intro a _
  obtain ⟨b, hb⟩ := i.app_surjective V hv a
  have hm : i.app V b ∈ T := top.ge (show b ∈ (⊤ : Subring Γ(projectiveSpaceOver n S,V)) from trivial)
  exact (congrArg (fun z => z ∈ T) hb).mp hm

variable {K : Type u} [Field K]

theorem embedding_generators {m : ℕ} (p : X ⟶ Spec (.of K))
    (j : X ⟶ projectiveSpaceOver m (Spec (.of K))) [IsClosedImmersion j]
    (hj : j ≫ (projectiveSpaceOver m (Spec (.of K)) ↘ Spec (.of K)) = p) :
    ChartGenerators p (pullbackCoordSection (integralProjection j)) := by
  subst p
  let g := integralProjection j
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hc := projectiveSpaceOver.iSup_standardChart m (Spec (.of K))
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hc.ge (show j x ∈ (⊤ : (projectiveSpaceOver m (Spec (.of K))).Opens) from trivial))
    exact ⟨k, (coord_open g k).ge hk⟩
  · intro k
    rw [coord_open]
    exact standard_preimage_affine j k
  · intro k T hT hgen
    apply standard_preimage_generators j k _ (coord_open g k) T hT
    let ψ := g.appLE (integralChart k) (nvCover (pullbackCoordSection g) k) (coord_open g k).le
    have top : T.comap ψ.hom = ⊤ := by
      apply integralChart_generated
      intro l
      exact (congrArg (fun z => z ∈ T) (coord_ratio g k l)).mpr (hgen l)
    exact fun a => top.ge (show a ∈ (⊤ : Subring Γ(projectiveSpaceAtUniverse.{u} m, integralChart k)) from trivial)

/-- The pullback of the hyperplane bundle along the given embedding.
The projection to the integral model is affine since S is affine. -/
theorem embedding_ample :
    Stacks.Ample.IsAmple X
      ((Scheme.Modules.pullback (integralProjection i)).obj (twistingSheafAtUniverse n)) := by
  letI : IsAffineHom (integralProjection i) :=
    inferInstanceAs (IsAffineHom (i ≫ projectiveSpaceOver.toIntegralAtUniverse n S))
  exact Stacks.AmplePullback.isAmple_modulePullback_of_isAffineHom
    (integralProjection i) (twistingSheafAtUniverse n)
    (Stacks.ProjectiveSpace.isAmple_twistingSheaf_one (ULift.{u} ℤ) n)

end QHD.StacksBridge.Noether
