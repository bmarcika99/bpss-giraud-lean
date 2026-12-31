import QHD.StacksBridge.RationalPolarization
import StacksFrontier.AlgebraicGeometry.TwistPullbackRatio.Comparison
import StacksFrontier.AlgebraicGeometry.ProjTwistSection.AwayRatio
import StacksFrontier.AlgebraicGeometry.AmpleImmersionReduction.Charts

/-! # Coordinate ratios on the integral model of projective space -/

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

variable {X : Scheme.{u}} {n : ℕ}

abbrev integralChart (j : Fin (n + 1)) : (projectiveSpaceAtUniverse.{u} n).Opens :=
  AlgebraicGeometry.Proj.basicOpen (coordGrading.{u} n) (MvPolynomial.X j)

theorem integralChart_affine (j : Fin (n + 1)) :
    IsAffineOpen (integralChart.{u} j) :=
  AlgebraicGeometry.Proj.isAffineOpen_basicOpen (coordGrading.{u} n) _
    (X_mem_coordGrading_one j) Nat.one_pos

theorem integralChart_generated (j : Fin (n + 1))
    (T : Subring Γ(projectiveSpaceAtUniverse.{u} n, integralChart j))
    (ht : ∀ l, (AlgebraicGeometry.Proj.awayToSection (coordGrading.{u} n)
      (MvPolynomial.X j)).hom (coordFrac.{u} j l) ∈ T) : T = ⊤ := by
  let e := Stacks.ProjTwistSection.chartSectionsEquiv.{u} n j
  have h : T.comap e.toRingHom = ⊤ :=
    Stacks.ProjectiveChart.subring_eq_top_of_ratio_mem j _ (fun l => by
      have hratio : Stacks.ProjectiveChart.ratio (ULift.{u} ℤ) j l =
          coordFrac.{u} j l := by
        apply HomogeneousLocalization.val_injective
        simp [Stacks.ProjectiveChart.ratio, Stacks.TwistPullbackPinned.coordFrac,
          HomogeneousLocalization.Away.isLocalizationElem,
          HomogeneousLocalization.Away.val_mk, pow_one]
      change e (Stacks.ProjectiveChart.ratio (ULift.{u} ℤ) j l) ∈ T
      rw [Stacks.ProjTwistSection.chartSectionsEquiv_apply, hratio]
      exact ht l)
  apply top_unique
  intro r _
  obtain ⟨z, rfl⟩ := e.surjective r
  exact h.ge (show z ∈ (⊤ : Subring _) from trivial)

variable (g : X ⟶ projectiveSpaceAtUniverse.{u} n)

theorem coord_open (j : Fin (n + 1)) :
    nvCover (pullbackCoordSection g) j = g ⁻¹ᵁ integralChart j := by
  let M := twistingSheafAtUniverse.{u} n
  let s := coordGlobalSection.{u} n j
  have e : pullbackGlobalSections g M s =
      Stacks.NonvanishingPullback.pullbackGlobalSection g M s := by
    change ((Scheme.Modules.pullback g).obj M).presheaf.map
      (eqToHom (show g ⁻¹ᵁ (⊤ : (projectiveSpaceAtUniverse.{u} n).Opens) = ⊤ from rfl)).op
      (Stacks.NonvanishingPullback.pullbackGlobalSection g M s) = _
    exact Functor.map_id_apply _ _ _
  ext x
  change x ∈ Stacks.Ample.nonvanishingLocus ((Scheme.Modules.pullback g).obj M)
    (pullbackGlobalSections g M s) ↔ g x ∈ integralChart j
  rw [e]
  change x ∈ Stacks.Ample.nonvanishingLocus
      ((RingedSpaceModuleAdjunction.modulePullback g.toLRSHom.toShHom).obj M)
      (Stacks.NonvanishingPullback.pullbackGlobalSection g M s) ↔
    g x ∈ integralChart j
  exact (Stacks.NonvanishingPullback.mem_nonvanishingLocus_pullback_iff g M s x).trans
    (Stacks.AlgebraicGeometry.CommonDegreeTwist.mem_nonvanishingLocus_degreeSection_iff'
      (coordGrading.{u} n) 1 1 ⟨MvPolynomial.X j, X_mem_coordGrading_one j⟩
      (by rw [whereInvertible_coordGrading_eq_top]; trivial))

theorem coord_ratio (i j : Fin (n + 1)) :
    g.appLE (integralChart i) (nvCover (pullbackCoordSection g) i) (coord_open g i).le
      ((AlgebraicGeometry.Proj.awayToSection (coordGrading.{u} n)
        (MvPolynomial.X i)).hom (coordFrac.{u} i j)) =
      ratio (pullbackCoordSection g) i j := by
  let s := pullbackCoordSection g
  let h := (coord_open g i).le
  have e := congrArg (pullbackSectionOn g (twistingSheafAtUniverse.{u} n) (integralChart i))
    (coordGlobalSection_res_eq.{u} n i j)
  rw [pullbackSectionOn_smul, pullbackGlobalSections_res, pullbackGlobalSections_res] at e
  have he : resT (g ⁻¹ᵁ integralChart i) (s j) =
      g.app (integralChart i) ((AlgebraicGeometry.Proj.awayToSection (coordGrading.{u} n)
        (MvPolynomial.X i)).hom (coordFrac.{u} i j)) • resT (g ⁻¹ᵁ integralChart i) (s i) := e
  have t := congrArg (resM h) he
  rw [resM_smul, resM_resT, resM_resT] at t
  exact eq_of_smul_eq_smul (s i) le_rfl (t.symm.trans (ratio_smul s i j).symm)

end QHD.StacksBridge.Noether
