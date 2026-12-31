import QHD.StacksBridge.SurfaceRRIntersection
import QHD.StacksBridge.SurfaceField
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingExtension
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.SmoothEquidimensionalOverField
import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothMorphisms.Basic
import StacksFrontier.AlgebraicGeometry.Descent.LocalProperties.Reduced
import StacksFrontier.AlgebraicGeometry.RelativeDifferentialStalkMap.StandardSmooth
import StacksFrontier.AlgebraicGeometry.AffineDifferentials.SpecKaehlerEquiv
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.FinitePresentation
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFreeRank.Sheaf
import StacksFrontier.AlgebraicGeometry.Scheme.QuasiCoherent.AffineLocalFree

/-! # Surface Euler characteristics and smooth cotangent rank

The cotangent calculation uses only a standard smooth affine chart, as
in AxiomMath/Stacks (Apache-2.0), Different/TheDifferent/SmoothFormula.
No theory of the different or of relative dualizing complexes is needed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

/-- Reducedness is local for the smooth topology.
Use the cover consisting of p and the identity on the base. -/
theorem reduced {X Y : Scheme.{u}} (p : X ⟶ Y) [Smooth p] [AlgebraicGeometry.IsReduced Y] :
    AlgebraicGeometry.IsReduced X := by
  have : ObjectProperty.IsLocal (fun T : Scheme.{u} => AlgebraicGeometry.IsReduced T)
      (Scheme.precoverage @Smooth) := AlgebraicGeometry.isReduced_isLocal_smooth
  let V : Bool → Scheme.{u} := fun b => match b with | true => X | false => Y
  let q : ∀ b, V b ⟶ Y := fun b => match b with | true => p | false => 𝟙 Y
  have hq : Presieve.ofArrows V q ∈ Scheme.precoverage @Smooth Y := by
    rw [Scheme.ofArrows_mem_precoverage_iff (P := @Smooth)]
    refine ⟨fun y => ⟨false, y, by simp [q, V]⟩, fun b => ?_⟩
    cases b <;> infer_instance
  exact ObjectProperty.IsLocal.component (P := fun T : Scheme.{u} => AlgebraicGeometry.IsReduced T)
    hq p (Presieve.ofArrows.mk (Y := V) (f := q) true) inferInstance

variable {K : Type u} [Field K] {X : Scheme.{u}}

theorem surface_chi (p : X ⟶ Spec (.of K)) [IsProper p]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (G : X.Modules) :
    surfaceEuler p G = chi p G := by
  let a : ℕ → ℤ := fun n =>
    (-1 : ℤ) ^ n * (Module.finrank K (cohomologyOverField K p G n) : ℤ)
  have hs : Function.support a ⊆ (↑(Finset.range 3) : Set ℕ) := by
    intro n hn
    change n ∈ Finset.range 3
    rw [Finset.mem_range]
    by_contra h
    have hz := isZero_cohomologyOverField_of_topologicalKrullDim_le K p G
      (d := 2) (i := n) hd (by omega)
    letI : Subsingleton (cohomologyOverField K p G n) := ModuleCat.subsingleton_of_isZero hz
    have hzero : Module.finrank K (cohomologyOverField K p G n) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact hn (by simp [a,hzero])
  have rank (n : ℕ) :
      Module.finrank K (cohomologyOverField K p G n) = hDim (RingHom.id K) p n G :=
    (overFieldIso p G n).toLinearEquiv.finrank_eq
  change surfaceEuler p G = ∑ᶠ n, a n
  rw [finsum_eq_sum_of_support_subset a hs]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,a,rank,surfaceEuler,fieldEuler] <;> ring

open Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.QuasicoherentBaseChange
open scoped ModuleCat.Algebra

/-- The affine tilde construction turns a basis of sections into a local
trivialization, with the same rank. This is the arbitrary-rank version of
OpenCech.free_on_affine_of_basis. -/
private theorem free_on_affine_of_basis_rank (F : X.Modules) [F.IsQuasicoherent]
    {U : X.Opens} (hU : IsAffineOpen U) (n : ℕ)
    (b : Module.Basis (Fin n) Γ(X,U) Γ(F,U)) :
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) := by
  classical
  letI : IsAffine (U : Scheme.{u}) := hU
  let ρ := ULift.{u} (Fin n)
  let c : Module.Basis ρ Γ(X,U) Γ(F,U) := b.reindex Equiv.ulift.symm
  let e : ModuleCat.of Γ(X,U) Γ(F,U) ≅ ModuleCat.of Γ(X,U) (ρ →₀ Γ(X,U)) :=
    c.repr.toModuleIso
  let eFree : F.restrict hU.fromSpec ≅
      SheafOfModules.free (R := (Spec Γ(X,U)).ringCatSheaf) ρ :=
    (Stacks.Modules.tildeIsoRestrictFromSpec F hU).symm ≪≫
      (tilde.functor Γ(X,U)).mapIso e ≪≫ tildeFinsupp ρ
  have hcomp : hU.isoSpec.hom ≫ hU.fromSpec = U.ι := by
    rw [← hU.isoSpec_inv_ι, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  letI : IsOpenImmersion hU.isoSpec.hom := IsOpenImmersion.of_isIso _
  exact ⟨(Scheme.Modules.restrictFunctorCongr hcomp).symm.app _ ≪≫
    (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app _ ≪≫
    (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso eFree ≪≫
    (Stacks.Modules.freeRestrictIso hU.isoSpec.hom ρ).symm⟩

/-- The basis of the relative differentials on a standard smooth affine
chart has the prescribed rank, without using the different. -/
theorem smooth_cotangent_rank {S X : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      p.relativeDifferentials n := by
  classical
  letI : p.relativeDifferentials.IsQuasicoherent := by
    first
    | exact Scheme.Hom.isQuasicoherent_relativeDifferentials p
    | infer_instance
  apply (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ n).mp
  intro x
  obtain ⟨W, hW, U, hU, hxU, e, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := p) x
  let := Stacks.Smooth.algebraAppLE p e
  have hs : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, W) Γ(X, U) := hstd
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := hs.out
  have : Finite ι := hι
  have : Finite σ := hσ
  have hcard : Nat.card ((Set.range P.map)ᶜ : Set ι) = n :=
    (Stacks.RelativeDifferentialStalkMap.natCard_compl_range_map P).trans hP
  let cmp : KaehlerDifferential Γ(S,W) Γ(X,U) ≃ₗ[Γ(X,U)] Γ(p.relativeDifferentials,U) :=
    (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
      p hU e hW).choose.symm.toLinearEquiv
  let basis : Module.Basis (Fin n) Γ(X,U) Γ(p.relativeDifferentials,U) :=
    (P.basisKaehler.reindex (Finite.equivFinOfCardEq hcard)).map cmp
  exact ⟨U, hxU, free_on_affine_of_basis_rank p.relativeDifferentials hU n basis⟩

theorem cotangent_rank (p : X ⟶ Spec (.of K)) [Smooth p]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      p.relativeDifferentials 2 := by
  letI := smoothOfRelativeDimension_of_equidimensional K p eqd 2 hd
  exact smooth_cotangent_rank p 2

end QHD.StacksBridge.SurfaceRR
