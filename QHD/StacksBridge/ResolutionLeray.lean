import QHD.StacksBridge.LocalSurfaceLeray
import QHD.StacksBridge.StalkTangentRestriction
import QHD.StacksBridge.ExceptionalFamilyFromResolution

/-! # The two Leray comparisons for a compactified resolution -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4700000
set_option synthInstance.maxHeartbeats 550000

variable {Y Z : Scheme.{u}} (ρ : Z ⟶ Y) (x : Y)

/-- Projectivity of a resolution is preserved by passage to the local base change
`Z ×_Y Spec 𝒪_{Y,x}`.  This is the local projectivity input used by the
exceptional-divisor construction, now obtained from the global resolution. -/
theorem stalkBaseChangeStructure_projective (hproj : IsProjectiveMorphism ρ) :
    IsProjectiveMorphism (stalkBaseChangeStructure ρ x) := by
  change IsProjectiveMorphism (pullback.snd ρ (Y.fromSpecStalk x))
  exact hproj.baseChange (Y.fromSpecStalk x)

/-- The local base change of a projective resolution is proper. -/
theorem stalkBaseChangeStructure_proper (hproj : IsProjectiveMorphism ρ) :
    IsProper (stalkBaseChangeStructure ρ x) :=
  isProper_of_isProjectiveMorphism _ (stalkBaseChangeStructure_projective ρ x hproj)

/-- If a resolution is an isomorphism away from a closed point, then its
base change to the local spectrum is an isomorphism over the punctured local
spectrum.  The key point is that the punctured local spectrum is precisely
the inverse image of the complement of the closed point under
`Spec 𝒪_{Y,x} ⟶ Y`; after restricting the original cartesian square, the
claim is ordinary stability of isomorphisms under base change. -/
theorem stalkBaseChangeStructure_isIso_punctured_of_isIso_away
    (hx : IsClosed ({x} : Set Y))
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))) :
    IsIso (stalkBaseChangeStructure ρ x ∣_
      QHD.StacksBridge.puncturedSpectrum (Y.presheaf.stalk x)) := by
  let A := Y.presheaf.stalk x
  let q := Y.fromSpecStalk x
  let p := stalkBaseChangeStructure ρ x
  let U : Y.Opens := ⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩
  let V : (Spec A).Opens := q ⁻¹ᵁ U
  have hpunctured : V = QHD.StacksBridge.puncturedSpectrum A := by
    refine TopologicalSpace.Opens.ext ?_
    ext z
    change q z ≠ x ↔ z ≠ IsLocalRing.closedPoint A
    constructor
    · intro hz hclosed
      subst z
      exact hz Scheme.fromSpecStalk_closedPoint
    · intro hz hq
      apply hz
      exact q.isEmbedding.injective (hq.trans Scheme.fromSpecStalk_closedPoint.symm)
  have haway : IsIso (ρ ∣_ U) := by
    simpa [U] using away
  have t : IsPullback (ρ ⁻¹ᵁ U).ι (ρ ∣_ U) ρ U.ι :=
    (isPullback_morphismRestrict ρ U).flip
  have big : IsPullback
      ((p ⁻¹ᵁ V).ι ≫ stalkBaseChangeι ρ x)
      (p ∣_ V) ρ ((q ∣_ U) ≫ U.ι) := by
    rw [morphismRestrict_ι q U]
    exact ((isPullback_morphismRestrict p V).paste_vert
      (IsPullback.of_hasPullback ρ q).flip).flip
  have hw : ((p ⁻¹ᵁ V).ι ≫ stalkBaseChangeι ρ x) ≫ ρ =
      ((p ∣_ V) ≫ (q ∣_ U)) ≫ U.ι := by
    rw [Category.assoc]
    exact big.w
  obtain ⟨r, hpb⟩ : ∃ r : (p ⁻¹ᵁ V).toScheme ⟶ (ρ ⁻¹ᵁ U).toScheme,
      IsPullback r (p ∣_ V) (ρ ∣_ U) (q ∣_ U) := by
    refine ⟨t.lift _ _ hw, IsPullback.of_right ?_ (t.lift_snd _ _ hw) t⟩
    rw [t.lift_fst]
    exact big
  have hlocal : IsIso (p ∣_ V) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback hpb haway
  rw [← hpunctured]
  exact hlocal

theorem dimension_away_of_restriction (U : Y.Opens) (hU : ∀ y, y ≠ x → y ∈ U)
    (hi : IsIso (ρ ∣_ U)) :
    ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  intro y hy
  let a : U.toScheme := ⟨y,hU y hy⟩
  letI : IsIso (ρ ∣_ U) := hi
  have hv : (MorphismProperty.isomorphisms Scheme)
      ((ρ ∣_ U).fiberToSpecResidueField a) := by
    change IsIso (pullback.snd (ρ ∣_ U) (U.toScheme.fromSpecResidueField a))
    infer_instance
  letI : IsIso (ρ.fiberToSpecResidueField y) :=
    (AlgebraicGeometry.prop_fiberToSpecResidueField_of_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) ρ U a).mp hv
  let e := asIso (ρ.fiberToSpecResidueField y)
  have he : topologicalKrullDim (ρ.fiber y) = topologicalKrullDim (Spec (Y.residueField y)) :=
    IsHomeomorph.topologicalKrullDim_eq e.hom (Scheme.homeoOfIso e).isHomeomorph
  rw [he]
  exact (topologicalKrullDim_spec_field (k := Y.residueField y)).le

variable {K : Type u} [Field K] (p : Y ⟶ Spec (.of K))
    [Algebra K (Y.presheaf.stalk x)] [IsProper ρ]
    (hx : IsClosed ({x} : Set Y))
    [IsNoetherianRing (Y.presheaf.stalk x)]
    (proj : HasProjectiveEmbedding (Y.presheaf.stalk x) (stalkBaseChange ρ x))
    (dim : topologicalKrullDim ((stalkBaseChangeStructure ρ x).fiber
      (IsLocalRing.closedPoint (Y.presheaf.stalk x))) ≤ 1)
    (away : ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k))

include hx proj dim away coeff in
theorem functions_edge [IsIntegral Z] [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Z]
    (bir : IsBirational ρ) :
    Nonempty (LerayEdge p (ρ ≫ p) (structureModule Y) (structureModule Z)
      (fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) 1
        (structureModule (stalkBaseChange ρ x)))) := by
  letI : (structureModule Z).IsCoherent := structureSheaf_isCoherent Z
  letI : (structureModule Z).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  exact local_edge p ρ x hx proj dim away coeff (resolution_structureSheaf_pushforward_iso ρ bir).symm
    (Stacks.PullbackAlgebra.pullbackUnitIso (stalkBaseChangeι ρ x).toLRSHom.toShHom)

include hx proj dim away coeff in
theorem tangent_edge [LocallyOfFinitePresentation (ρ ≫ p)] [IsLocallyNoetherian Z]
    (lift : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ≅ tangentSheaf p) :
    Nonempty (LerayEdge p (ρ ≫ p) (tangentSheaf p) (tangentSheaf (ρ ≫ p))
      (fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) 1
        (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
          (stalkBaseChangeStructure ρ x))))) := by
  letI : (tangentSheaf (ρ ≫ p)).IsCoherent := relativeTangent_coherent (ρ ≫ p)
  letI : (tangentSheaf (ρ ≫ p)).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  exact local_edge p ρ x hx proj dim away coeff lift (stalk_tangent p ρ x coeff)

include hx proj dim away coeff in
/-- The Leray edge for the actual pushforward of the resolution tangent
sheaf, before making any identification with the tangent sheaf downstairs.
This isolates the spectral-sequence calculation from the separate
geometric question whether every downstairs vector field lifts. -/
theorem tangent_pushforward_edge [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsLocallyNoetherian Z] :
    Nonempty (LerayEdge p (ρ ≫ p)
      ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)))
      (tangentSheaf (ρ ≫ p))
      (fieldH (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x) 1
        (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
          (stalkBaseChangeStructure ρ x))))) := by
  let F := tangentSheaf (ρ ≫ p)
  letI : F.IsCoherent := relativeTangent_coherent (ρ ≫ p)
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  exact local_edge p ρ x hx proj dim away coeff (Iso.refl _)
    (stalk_tangent p ρ x coeff)

include hx proj dim away coeff in
/-- The Euler-characteristic comparison supplied by Leray for the
pushforward tangent sheaf.  The finite-dimensionality inputs are kept
explicit so this statement does not smuggle in a coherence or properness
claim for the pushforward. -/
theorem tangent_pushforward_euler [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsLocallyNoetherian Z]
    (finiteY : SurfaceFinite p
      ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))))
    (finiteZ : SurfaceFinite (ρ ≫ p) (tangentSheaf (ρ ≫ p))) :
    surfaceEuler p ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) =
      surfaceEuler (ρ ≫ p) (tangentSheaf (ρ ≫ p)) +
        Module.finrank K (fieldH (algebraMap K (Y.presheaf.stalk x))
          (stalkBaseChangeStructure ρ x) 1
          (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
            (stalkBaseChangeStructure ρ x)))) := by
  obtain ⟨E⟩ := tangent_pushforward_edge ρ x p hx proj dim away coeff
  exact (E.euler finiteY finiteZ).2

end QHD.StacksBridge.Leray
