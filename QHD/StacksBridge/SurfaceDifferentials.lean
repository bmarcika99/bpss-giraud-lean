import QHD.StacksBridge.AffineTangent
import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.RankSections
import StacksFrontier.AlgebraicGeometry.InternalHomLocalKernel.Basic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerRank

/-! # Consequences of the rank of the cotangent sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.OpenCech.Tangent

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}} {U : X.Opens}

open Stacks.AlgebraicGeometry.CoherenceCriteria

variable (p : X ⟶ Spec (.of K))

theorem canonical_inv
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} p.relativeDifferentials 2] :
    InvertibleLine (canonicalTwo p) :=
  Scheme.Modules.isInvertible_exteriorPower_self p.relativeDifferentials 2

theorem cotangent_qc
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} p.relativeDifferentials 2] :
    p.relativeDifferentials.IsQuasicoherent := by
  letI : SheafOfModules.IsFiniteLocallyFree.{u,u,u} p.relativeDifferentials :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p.relativeDifferentials 2
  exact isQuasicoherent_of_isFiniteLocallyFree p.relativeDifferentials

theorem coherent [IsLocallyNoetherian X]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} p.relativeDifferentials 2] :
    (tangentSheaf p).IsCoherent := by
  letI : SheafOfModules.IsFiniteLocallyFree.{u,u,u} p.relativeDifferentials :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p.relativeDifferentials 2
  exact Stacks.AlgebraicGeometry.InternalHomLocalKernel.isCoherent_dualSheaf
    p.relativeDifferentials (isCoherent_of_isFiniteLocallyFree X p.relativeDifferentials)

theorem finite_projective (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver ρ f).relativeDifferentials 2]
    [Algebra K Γ(X,U)] (base : OverBase ρ f U) (hu : IsAffineOpen U) :
    Module.Finite Γ(X,U) (KaehlerDifferential K Γ(X,U)) ∧
    Module.Projective Γ(X,U) (KaehlerDifferential K Γ(X,U)) := by
  let Ω := (resolutionOver ρ f).relativeDifferentials
  letI : Ω.IsQuasicoherent := cotangent_qc (resolutionOver ρ f)
  letI : SheafOfModules.IsFiniteLocallyFree.{u,u,u} Ω :=
    SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
      (resolutionOver ρ f).relativeDifferentials 2
  obtain ⟨hf,hp⟩ := SheafOfModules.module_finite_and_projective_sections Ω ⟨U,hu⟩
  letI : Module.Finite Γ(X,U) Γ(Ω,U) := hf
  letI : Module.Projective Γ(X,U) Γ(Ω,U) := hp
  obtain ⟨e,_⟩ := affine_differentials ρ f base hu
  exact ⟨Module.Finite.equiv e.symm,Module.Projective.of_equiv e.symm⟩

end QHD.StacksBridge.OpenCech.Tangent
