import QHD.StacksBridge.AnalyticSurfaceConnected
import QHD.StacksBridge.AnalyticPositiveComparisons
import QHD.StacksBridge.GiraudHolomorphic

/-! # The projective comparison for the BPSS obstruction

The two surfaces may be defined over different subfields of ℂ. Use the
actual complex points of each scalar extension for both cohomology and
the maps of topological pairs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel Manifold ContDiff

universe v

namespace QHD.StacksBridge.HodgeComparison

open QHD.StacksBridge.Analytification QHD.Deformation.RationalHomology SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 520000
attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing

private theorem charZero_over_complex (K : Type) [Field K] [Algebra K ℂ] : CharZero K := by
  constructor
  intro m n h
  apply Nat.cast_injective (R := ℂ)
  simpa only [map_natCast] using congrArg (algebraMap K ℂ) h

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
    [Smooth p] [GeometricallyConnected p]

/-- Coherent comparison on the intrinsic atlas, including its connectedness proof. -/
theorem forms_of_smooth_projective (proj : IsProjectiveMorphism p)
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    letI := smoothSurfaceAtlas p eqd hd
    letI := smoothSurfaceAtlas_manifold p eqd hd
    FormsComparison p (bettiRing (complexManifoldSpace p) ℂ)
      (bettiScalars (complexManifoldSpace p) ℂ) (holomorphicPlus (complexManifoldSpace p)) := by
  letI := complexManifold_connected p eqd hd
  exact projective_formsComparison p eqd hd proj

/-- The surface identities and topological finiteness used in the replacement. -/
theorem projective_surface_euler (proj : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) :
    hodgeEuler p = euler4 (complexManifoldSpace p) ∧
    FiniteHomology (complexManifoldSpace p) ∧
    (∀ n : ℕ, 4 < n → Subsingleton (H (complexManifoldSpace p) n)) ∧
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 (complexManifoldSpace p) := by
  letI := charZero_over_complex K
  letI : IsProper p := isProper_of_isProjectiveMorphism p proj
  letI := integral_of_geometrically_connected_smooth p
  let eqd := TopologicalSpace.Equidimensional.of_preirreducibleSpace X
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p proj).1
  letI : T2Space (complexManifoldSpace p) := (complexFibre_topology p proj).2.1
  have forms := forms_of_smooth_projective p proj eqd hd
  obtain ⟨e,fin,high⟩ := hodge_topological_of_forms p (V := complexManifoldSpace p) eqd hd forms
  exact ⟨e,fin,high,tangent_bpss_of_forms p (V := complexManifoldSpace p) proj eqd hd forms⟩

variable {J : Type} [Field J] [Algebra J ℂ] {Y : Scheme.{0}} (q : Y ⟶ Spec (.of J))
    [Smooth q] [GeometricallyConnected q]

/-- Supply both surface identities to the compact comparison. The only
topological inputs are the two inclusions, the exceptional homology
and the identification of the relative groups. -/
theorem compact_comparisons_of_projective
    (proj : IsProjectiveMorphism p) (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (proj' : IsProjectiveMorphism q) (hd' : topologicalKrullDim Y = ((2 : ℕ) : WithBot ℕ∞))
    {ι : Type v} {D F : TopCat.{0}}
    (j : D ⟶ complexManifoldSpace p) (k : F ⟶ complexManifoldSpace q)
    [CategoryTheory.Mono j] [CategoryTheory.Mono k]
    (divisor : Exceptional ι D) (exterior : ∀ n, relativeH j n ≃ₗ[ℚ] relativeH k n) :
    ∃ spaces : SingularReplacement ι F,
      spaces.resolved = complexManifoldSpace p ∧ spaces.generic = complexManifoldSpace q ∧
      surfaceEuler q (tangentSheaf q) =
        14 * surfaceEuler q (structureModule Y) - 2 * euler4 spaces.generic ∧
      surfaceEuler p (tangentSheaf p) =
        14 * surfaceEuler p (structureModule X) - 2 * euler4 spaces.resolved := by
  letI := charZero_over_complex K
  letI := charZero_over_complex J
  letI := integral_of_geometrically_connected_smooth p
  letI := integral_of_geometrically_connected_smooth q
  let eqd := TopologicalSpace.Equidimensional.of_preirreducibleSpace X
  let eqd' := TopologicalSpace.Equidimensional.of_preirreducibleSpace Y
  letI := smoothSurfaceAtlas p eqd hd
  letI := smoothSurfaceAtlas_manifold p eqd hd
  letI := smoothSurfaceAtlas q eqd' hd'
  letI := smoothSurfaceAtlas_manifold q eqd' hd'
  letI : CompactSpace (complexManifoldSpace p) := (complexFibre_topology p proj).1
  letI : T2Space (complexManifoldSpace p) := (complexFibre_topology p proj).2.1
  letI : CompactSpace (complexManifoldSpace q) := (complexFibre_topology q proj').1
  letI : T2Space (complexManifoldSpace q) := (complexFibre_topology q proj').2.1
  exact compact_comparisons_of_forms p q (V := complexManifoldSpace p) (W := complexManifoldSpace q)
    proj eqd hd (forms_of_smooth_projective p proj eqd hd)
    proj' eqd' hd' (forms_of_smooth_projective q proj' eqd' hd') j k divisor exterior

end QHD.StacksBridge.HodgeComparison
