import QHD.StacksBridge.TangentAction
import StacksFrontier.AlgebraicGeometry.ConormalSequenceRight.Basic
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleBaseChange
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SubmoduleKer

/-! # The logarithmic tangent sheaf as an intersection of conormal kernels

For each exceptional component, the conormal differential gives a normal-
derivative map from the ordinary tangent sheaf to the pushforward of the
dual conormal sheaf.  The logarithmic tangent sheaf is the intersection of
the kernels of these maps.  Using an indexed infimum avoids requiring an
infinite product in the category of scheme modules.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open scoped ModuleCat.Algebra

/- Match the local reducibility setup used by Stacks' submodule-on-schemes
   results, so `X.Modules` unfolds to its underlying sheaf-of-modules type
   when applying the indexed-infimum lemmas. -/
attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

universe u v

namespace QHD.StacksBridge.LogTangent

variable {X S Z : Scheme.{u}}

/-- The canonical dual-pullback comparison is an isomorphism when the
ambient relative differentials are finite locally free. -/
theorem normalDerivativeMap_dualPullback_isIso (p : X ⟶ S) (i : Z ⟶ X)
    [IsImmersion i]
    (hΩ : SheafOfModules.IsFiniteLocallyFree p.relativeDifferentials) :
    IsIso (Stacks.Chow.pullbackDualMap i p.relativeDifferentials) :=
  Stacks.Chow.pullbackDualMap_isIso i p.relativeDifferentials hΩ

/-- The normal-derivative map associated to an immersion.  It is the
canonical pullback-dual comparison followed by the dual of the conormal
differential, transposed across the pullback--pushforward adjunction. -/
noncomputable def normalDerivativeMap (p : X ⟶ S) (i : Z ⟶ X)
    [IsImmersion i] :
    dualSheaf p.relativeDifferentials ⟶
      (Scheme.Modules.pushforward i).obj (dualSheaf (conormalSheaf i)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (dualSheaf p.relativeDifferentials) ≫
    (Scheme.Modules.pushforward i).map
      (Stacks.Chow.pullbackDualMap i p.relativeDifferentials ≫
        dualMap (Stacks.ConormalSequenceRight.conormalDifferential i p))

/-- The logarithmic tangent subsheaf: the intersection of the kernels of
all normal-derivative maps along the prescribed family of components. -/
noncomputable def logarithmicTangentSubmodule {ι : Type v} (p : X ⟶ S)
    (E : ι → X.IdealSheafData) :
    (dualSheaf p.relativeDifferentials).Submodule :=
  ⨅ i : ι,
    SheafOfModules.Submodule.ker (normalDerivativeMap p (E i).subschemeι)

/-- The logarithmic tangent sheaf associated to the component family `E`.
It is constructed as the sheaf of modules associated to the intersection of
normal-derivative kernels. -/
abbrev logarithmicTangentSheaf {ι : Type v} (p : X ⟶ S)
    (E : ι → X.IdealSheafData) : X.Modules :=
  (logarithmicTangentSubmodule p E).toSheafOfModules

/-- The canonical inclusion of the logarithmic tangent sheaf into the
ordinary tangent sheaf. -/
noncomputable def logarithmicTangentInclusion {ι : Type v} (p : X ⟶ S)
    (E : ι → X.IdealSheafData) :
    logarithmicTangentSheaf p E ⟶ dualSheaf p.relativeDifferentials :=
  (logarithmicTangentSubmodule p E).ι

/-- The canonical inclusion of the logarithmic tangent sheaf is a
monomorphism. -/
theorem logarithmicTangentInclusion_mono {ι : Type v} (p : X ⟶ S)
    (E : ι → X.IdealSheafData) :
    CategoryTheory.Mono (logarithmicTangentInclusion p E) := by
  dsimp [logarithmicTangentInclusion]
  infer_instance

/-- The logarithmic tangent sheaf has zero normal derivative along each
member of the prescribed component family. -/
@[reassoc (attr := simp)]
theorem logarithmicTangentInclusion_comp_normalDerivativeMap
    {ι : Type v} (p : X ⟶ S) (E : ι → X.IdealSheafData) (i : ι) :
    logarithmicTangentInclusion p E ≫
      normalDerivativeMap p (E i).subschemeι = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  let L := logarithmicTangentSubmodule p E
  let K := SheafOfModules.Submodule.ker (normalDerivativeMap p (E i).subschemeι)
  have hle : L ≤ K := by
    change (⨅ j : ι,
      SheafOfModules.Submodule.ker (normalDerivativeMap p (E j).subschemeι)) ≤ K
    exact iInf_le _ i
  have hle' : L.toSubmodule ≤ K.toSubmodule :=
    SheafOfModules.Submodule.le_iff.mp hle
  have hs : s.val ∈ L.toSubmodule.obj (op U) := s.property
  have hK : s.val ∈ K.toSubmodule.obj (op U) :=
    (PresheafOfModules.Submodule.le_iff.mp hle') (op U) hs
  change PresheafOfModules.Hom.app
    (normalDerivativeMap p (E i).subschemeι).val (op U) s.val = 0
  exact (SheafOfModules.Submodule.mem_ker
    (normalDerivativeMap p (E i).subschemeι) (op U) s.val).mp hK

/-- A section belongs to the logarithmic tangent subsheaf exactly when
its normal derivative vanishes along every component. -/
theorem mem_logarithmicTangentSubmodule_iff {ι : Type v} (p : X ⟶ S)
    (E : ι → X.IdealSheafData) (U : X.Opens)
    (s : (dualSheaf p.relativeDifferentials).val.obj (op U)) :
    s ∈ (logarithmicTangentSubmodule p E).obj (op U) ↔
      ∀ i : ι,
        PresheafOfModules.Hom.app
          (normalDerivativeMap p (E i).subschemeι).val (op U) s = 0 := by
  change s ∈ (logarithmicTangentSubmodule p E).toSubmodule.obj (op U) ↔ _
  rw [logarithmicTangentSubmodule,
    SheafOfModules.Submodule.toSubmodule_iInf,
    iInf, PresheafOfModules.Submodule.sInf_obj]
  simp only [_root_.Submodule.mem_iInf, Set.forall_mem_range]
  change (∀ i : ι,
      s ∈ (PresheafOfModules.Submodule.ker
        (normalDerivativeMap p (E i).subschemeι).val).obj (op U)) ↔
    ∀ i : ι,
      PresheafOfModules.Hom.app
        (normalDerivativeMap p (E i).subschemeι).val (op U) s = 0
  simp only [PresheafOfModules.Submodule.mem_ker]

end QHD.StacksBridge.LogTangent

end
