import QHD.StacksBridge.TwoAffineResolutionCover
import StacksFrontier.AlgebraicGeometry.AmpleCluster.ProjImmersion
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace

/-!
# Projective resolutions have common affine neighbourhoods of finite sets

The projective finite-set proof is adapted from
StacksFrontier/AlgebraicGeometry/Picard/HilbertFunctorAffineFibres.lean,
AxiomMath/Stacks 0fda22615cc667db43a1f335ab21abba659c976e (Apache-2.0).
We only need its graded prime avoidance argument, not the Hilbert functor or
Segre embedding development.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace QHD.StacksBridge

/-- The projective embedding part of a projective resolution. We do not
need the equality of its structure morphism with f for the cover argument.
A projective morphism supplies this directly by definition. -/
def HasProjectiveEmbedding (A : Type u) [CommRing A] (X : Scheme.{u}) : Prop :=
  ∃ n : ℕ, ∃ i : X ⟶ projectiveSpaceOver n (Spec (.of A)), IsClosedImmersion i

/-- A finite set in a closed subscheme of projective space over an affine
base lies in one affine open. No infinitude hypothesis on the residue field
is necessary: graded prime avoidance permits forms of higher degree. -/
theorem exists_affine_open_of_projective_embedding {A : Type u} [CommRing A]
    {X : Scheme.{u}} (hproj : HasProjectiveEmbedding A X) {E : Set X} (hE : E.Finite) :
    ∃ U : X.Opens, IsAffineOpen U ∧ E ⊆ (U : Set X) := by
  obtain ⟨n, i, hi⟩ := hproj
  let : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  let q : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    i ≫ projectiveSpaceOver.toIntegralAtUniverse n (Spec (.of A))
  have : IsAffineHom q := by
    have := hi
    have : IsAffineHom (pullback.snd (terminal.from (Spec (.of A)))
        (terminal.from (projectiveSpaceAtUniverse.{u} n))) :=
      isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _)
        (inferInstance : IsAffineHom (terminal.from (Spec (.of A))))
    exact inferInstanceAs (IsAffineHom (i ≫ pullback.snd _ _))
  obtain ⟨g, hg, hEg⟩ := Stacks.AmpleCluster.exists_isAffineOpen_basicOpen_of_finite
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (hE.image q)
  exact ⟨q ⁻¹ᵁ Proj.basicOpen _ g, hg.preimage q, fun x hx => hEg ⟨x, hx, rfl⟩⟩

/-- The two-affine cover is obtained from the projective embedding and
closed-fibre dimension, without a cohomology hypothesis. -/
theorem exists_two_affine_projective_resolution_cover {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) [IsProper f]
    (hproj : HasProjectiveEmbedding A X)
    (hdim : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1) :
    ∃ U V : X.Opens, IsAffineOpen U ∧ IsAffineOpen V ∧ U ⊔ V = ⊤ :=
  exists_two_affine_resolution_cover f hdim
    (fun E hE _ => exists_affine_open_of_projective_embedding hproj hE)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.exists_affine_open_of_projective_embedding
#print axioms QHD.StacksBridge.exists_two_affine_projective_resolution_cover
