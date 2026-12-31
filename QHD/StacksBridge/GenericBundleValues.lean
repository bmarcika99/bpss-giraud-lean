import QHD.StacksBridge.CoordinateRings
import QHD.StacksBridge.DiagonalSymbols
import Mathlib.RingTheory.Flat.TorsionFree
import StacksFrontier.AlgebraicGeometry.FreeStalkBasis.LocalRank
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TorsionFree
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.HullExtensionUniqueness

/-! # Values of locally free sections at the generic point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct
open Stacks.SheafOfModules.TensorStalkRingedSpace

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {p : X ⟶ Spec (.of K)} [Algebra K X.functionField]

theorem bundle_display (hp : Coefficients (RingHom.id K) p) (F : X.Modules)
    [F.IsQuasicoherent] (q : ℕ)
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F (q + 1)) :
    ∃ v : ∀ (U : X.Opens) [Nonempty U], localH p F U →ₗ[K] genericForms X.functionField q,
      Displays p F v := by
  letI := hF
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u,u,u} F :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F (q + 1)
  have ht : Stacks.AlgebraicGeometry.ReflexiveModules.IsTorsionFree F := by
    refine (AlgebraicGeometry.isTorsionFree_iff_forall_isAffineOpen F).mpr ?_
    intro U hU
    by_cases h : Nonempty U
    · letI : IsDomain Γ(X,U) := IsIntegral.component_integral U
      letI : Module.Projective Γ(X,U) Γ(F,U) :=
        (AlgebraicGeometry.SheafOfModules.module_finite_and_projective_sections F ⟨U,hU⟩).2
      infer_instance
    · have hη : genericPoint X ∉ U := fun e => h ⟨⟨_, e⟩⟩
      letI := AlgebraicGeometry.subsingleton_sections_of_notMem_genericPoint F U hη
      exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _⟩
  let η := genericPoint X
  obtain ⟨b⟩ := AlgebraicGeometry.nonempty_stalkBasis_of_isFiniteLocallyFreeOfRank
    F (q + 1) hF η
  let g (U : X.Opens) [Nonempty U] := grpGerm X.toRingedSpace F.val η U (meets_eta U)
  let eval (U : X.Opens) [Nonempty U] (z : Γ(F,U)) : genericForms X.functionField q :=
    b.equivFun (g U z)
  have scalar (U : X.Opens) [Nonempty U] (r : Γ(X,U)) (z : Γ(F,U)) :
      eval U (r • z) = generic X U r • eval U z := by
    exact (congrArg (fun m => b.equivFun m)
      (stalkModule_germ_smul X.toRingedSpace F.val η U (meets_eta U) r z)).trans
      (b.equivFun.map_smul (ringGerm X.toRingedSpace η U (meets_eta U) r) (g U z))
  let v (U : X.Opens) [Nonempty U] : localH p F U →ₗ[K] genericForms X.functionField q :=
    { toFun := eval U
      map_add' := fun x y => (congrArg b.equivFun (map_add (g U) x y)).trans (b.equivFun.map_add _ _)
      map_smul' := by
        intro k x
        change eval U (sectionScalar p U k • (show Γ(F,U) from x)) = k • eval U x
        rw [scalar, show generic X U (sectionScalar p U k) = algebraMap K X.functionField k
          from constants hp U k, algebraMap_smul] }
  refine ⟨v, ?_, ?_, ?_⟩
  · intro U hU x y hxy
    exact AlgebraicGeometry.injective_generic_germ_of_isTorsionFree F ht (meets_eta U)
      (b.equivFun.injective hxy)
  · intro U hU V hV l z
    exact congrArg b.equivFun (TopCat.Presheaf.germ_res_apply (C := AddCommGrpCat.{u})
      F.val.presheaf (homOfLE l) η (meets_eta V) z)
  · intro U hU c z
    exact scalar U c z

end QHD.StacksBridge.Noether
