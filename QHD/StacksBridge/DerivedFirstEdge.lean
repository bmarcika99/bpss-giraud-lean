import QHD.StacksBridge.RingedCohomologyMap
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

/-! # The low degrees of the derived unit

For a left exact P, the cone of P(M)[0] → RP(M[0]) starts in degree
one. After a second right derived functor this gives an isomorphism
in degree zero and a monomorphism in degree one. The second assertion
does not require the vanishing of the first higher direct image.

The argument with the unit uses the construction of AxiomMath/Stacks
(Bound07QAHypotheses, Apache-2.0). We work only with the derived functor
API and prove the cone estimate directly from the homology sequence.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Stacks.Cohomology

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000

attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
attribute [local instance] Functor.commShiftRightDerivedFunctorPlus
  Functor.natTransCommShiftRightDerivedFunctorPlusUnit
  Functor.isTriangulated_rightDerivedFunctorPlus

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

theorem cone_of_single_isGE_one (T : Triangle (DerivedCategory B))
    (hT : T ∈ distTriang (DerivedCategory B))
    [T.obj₁.IsGE 0] [T.obj₁.IsLE 0] [T.obj₂.IsGE 0]
    (e : IsIso ((DerivedCategory.homologyFunctor B 0).map T.mor₁)) :
    T.obj₃.IsGE 1 := by
  letI : IsIso ((DerivedCategory.homologyFunctor B 0).map T.mor₁) := e
  rw [DerivedCategory.isGE_iff]
  intro j hj
  by_cases h : j = 0
  · subst j
    exact (DerivedCategory.HomologySequence.exact₃ T hT 0 1 (by decide)).isZero_X₂
      ((DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mp
        (inferInstanceAs (Epi ((DerivedCategory.homologyFunctor B 0).map T.mor₁))))
      ((DerivedCategory.isZero_of_isLE T.obj₁ 0 1 (by decide)).eq_of_tgt _ _)
  have hz := DerivedCategory.isZero_of_isGE T.obj₂ 0 j (by omega)
  by_cases hj' : j + 1 = 0
  · exact (DerivedCategory.HomologySequence.exact₃ T hT j 0 hj').isZero_X₂
      (hz.eq_of_src _ _)
      ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT j 0 hj').mp
        (inferInstanceAs (Mono ((DerivedCategory.homologyFunctor B 0).map T.mor₁))))
  exact (DerivedCategory.HomologySequence.exact₃ T hT j (j + 1) rfl).isZero_X₂
    (hz.eq_of_src _ _)
    ((DerivedCategory.isZero_of_isGE T.obj₁ 0 (j + 1) (by omega)).eq_of_tgt _ _)

theorem low_degrees_of_cone (T : Triangle (DerivedCategory C))
    (hT : T ∈ distTriang (DerivedCategory C)) [T.obj₃.IsGE 1] :
    IsIso ((DerivedCategory.homologyFunctor C 0).map T.mor₁) ∧
    Mono ((DerivedCategory.homologyFunctor C 1).map T.mor₁) := by
  have hz := DerivedCategory.isZero_of_isGE T.obj₃ 1 0 (by decide)
  haveI : Mono ((DerivedCategory.homologyFunctor C 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT (-1) 0 (by decide)).mpr
      ((DerivedCategory.isZero_of_isGE T.obj₃ 1 (-1) (by decide)).eq_of_src _ _)
  haveI : Epi ((DerivedCategory.homologyFunctor C 0).map T.mor₁) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff T hT 0).mpr (hz.eq_of_tgt _ _)
  exact ⟨isIso_of_mono_of_epi _,
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff T hT 0 1 (by decide)).mpr
      (hz.eq_of_src _ _)⟩

variable (P : A ⥤ B) [P.Additive] [EnoughInjectives A] [PreservesFiniteLimits P]

theorem single_unit_zero (M : A) :
    IsIso ((DerivedCategory.Plus.homologyFunctor B 0).map ((singleRightDerivedUnit P).app M)) := by
  haveI := Functor.isIso_homologyFunctor_map_rightDerivedFunctorPlusUnit_app_single P 0 M
  rw [singleRightDerivedUnit_app, Functor.map_comp, Functor.map_comp]
  infer_instance

variable [EnoughInjectives B] (L : B ⥤ C) [L.Additive]

theorem derived_unit_low_degrees (M : A) :
    IsIso ((DerivedCategory.Plus.homologyFunctor C 0).map
      (L.rightDerivedFunctorPlus.map ((singleRightDerivedUnit P).app M))) ∧
    Mono ((DerivedCategory.Plus.homologyFunctor C 1).map
      (L.rightDerivedFunctorPlus.map ((singleRightDerivedUnit P).app M))) := by
  let u := (singleRightDerivedUnit P).app M
  obtain ⟨Z, v, w, hT⟩ := distinguished_cocone_triangle u
  let T := Triangle.mk u v w
  let U := (DerivedCategory.Plus.ι (C := B)).mapTriangle.obj T
  have hU : U ∈ distTriang (DerivedCategory B) :=
    DerivedCategory.Plus.ι.map_distinguished T hT
  letI : (P.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj M)).IsGE 0 :=
    Functor.isGE_rightDerivedFunctorPlus_obj P _ 0
  letI : U.obj₁.IsGE 0 := inferInstanceAs
    ((DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor B 0).obj (P.obj M))).IsGE 0)
  letI : U.obj₁.IsLE 0 := inferInstanceAs
    ((DerivedCategory.Plus.ι.obj ((DerivedCategory.Plus.singleFunctor B 0).obj (P.obj M))).IsLE 0)
  letI : U.obj₂.IsGE 0 := inferInstanceAs
    ((DerivedCategory.Plus.ι.obj (P.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor A 0).obj M))).IsGE 0)
  have hZ : U.obj₃.IsGE 1 := cone_of_single_isGE_one U hU (single_unit_zero P M)
  letI : Z.IsGE 1 := (DerivedCategory.Plus.isGE_ι_obj_iff Z 1).mp hZ
  letI : (L.rightDerivedFunctorPlus.obj Z).IsGE 1 :=
    Functor.isGE_rightDerivedFunctorPlus_obj L Z 1
  let W := (DerivedCategory.Plus.ι (C := C)).mapTriangle.obj
    (L.rightDerivedFunctorPlus.mapTriangle.obj T)
  have hW : W ∈ distTriang (DerivedCategory C) :=
    DerivedCategory.Plus.ι.map_distinguished _
      (L.rightDerivedFunctorPlus.map_distinguished T hT)
  letI : W.obj₃.IsGE 1 := inferInstanceAs
    ((DerivedCategory.Plus.ι.obj (L.rightDerivedFunctorPlus.obj Z)).IsGE 1)
  exact low_degrees_of_cone W hW

end QHD.StacksBridge.HodgeComparison
