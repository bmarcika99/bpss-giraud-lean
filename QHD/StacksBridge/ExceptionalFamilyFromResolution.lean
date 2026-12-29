import QHD.StacksBridge.ProjectiveResolutionCover
import QHD.StacksBridge.ClosedFibreDimensionFromComponents
import QHD.StacksBridge.ResolutionCycles
import StacksFrontier.AlgebraicGeometry.GlobalSectionsOverField.SpecFieldSplitting
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.IsoTransport
import StacksFrontier.AlgebraicGeometry.QuasiProjective.HProjective

/-! # The exceptional-family dimension bound from a punctured resolution

For a resolution of an isolated surface singularity, the morphism is an
isomorphism over the punctured spectrum.  Its fibres there are therefore
isomorphic to residue-field spectra, hence have dimension zero.  This
constructs the `away` field of `ExceptionalFamily` instead of assuming it
as a separate dimension hypothesis.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace QHD.StacksBridge

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A : Type u} [CommRing A] [IsLocalRing A]
variable {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
variable (E : ι → X.IdealSheafData)

/-- Fibrewise form of the assertion that the resolution is an isomorphism
away from the closed point.  It is exactly the base-change consequence of
being an isomorphism over the punctured spectrum. -/
def PuncturedFibreIsomorphisms : Prop :=
  ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
    IsIso (f.fiberToSpecResidueField q)

/-- The punctured spectrum of a local ring, as an open subscheme of its
spectrum. -/
noncomputable def puncturedSpectrum (A : Type u) [CommRing A] [IsLocalRing A] :
    (Spec (.of A)).Opens := by
  let m : PrimeSpectrum A := IsLocalRing.closedPoint A
  have hmmax : m.asIdeal.IsMaximal := by
    change (IsLocalRing.maximalIdeal A).IsMaximal
    exact IsLocalRing.maximalIdeal.isMaximal A
  have hm : IsClosed ({m} : Set (PrimeSpectrum A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal m).2 hmmax
  exact ⟨({m} : Set (PrimeSpectrum A))ᶜ, hm.isOpen_compl⟩

/-- An isomorphism after restricting the resolution to the punctured
spectrum implies that every punctured fibre is the residue-field point. -/
theorem PuncturedFibreIsomorphisms.of_isIso_restrict
    {A : Type u} [CommRing A] [IsLocalRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    (h : IsIso (f ∣_ puncturedSpectrum A)) : PuncturedFibreIsomorphisms f := by
  intro q hq
  let v : (puncturedSpectrum A).toScheme :=
    ⟨q, by
      change q ∉ ({IsLocalRing.closedPoint A} : Set (PrimeSpectrum A))
      simpa only [Set.mem_singleton_iff] using hq⟩
  have hv : (MorphismProperty.isomorphisms Scheme)
      ((f ∣_ puncturedSpectrum A).fiberToSpecResidueField v) := by
    letI : IsIso (f ∣_ puncturedSpectrum A) := h
    change IsIso (CategoryTheory.Limits.pullback.snd
      (f ∣_ puncturedSpectrum A)
      ((puncturedSpectrum A).toScheme.fromSpecResidueField v))
    infer_instance
  exact (AlgebraicGeometry.prop_fiberToSpecResidueField_of_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme) f (puncturedSpectrum A) v).mp hv

/-- An H-projective presentation supplies the closed immersion required by
`HasProjectiveEmbedding`. -/
theorem hasProjectiveEmbedding_of_isProjectiveMorphism
    {A : Type u} [CommRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) (h : IsProjectiveMorphism f) :
    HasProjectiveEmbedding A X := by
  obtain ⟨n, i, hi, hif⟩ := h
  exact ⟨n, i, hi⟩

namespace ExceptionalFamily

/-- A fibre isomorphism away from the closed point forces the corresponding
fibre to have dimension zero. -/
theorem fibre_dim_zero_of_punctured_iso
    (haway : PuncturedFibreIsomorphisms f) (q : PrimeSpectrum A)
    (hq : q ≠ IsLocalRing.closedPoint A) :
    topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞) := by
  letI : IsIso (f.fiberToSpecResidueField q) := haway q hq
  let e : f.fiber q ≅ Spec ((Spec (.of A)).residueField q) :=
    asIso (f.fiberToSpecResidueField q)
  have heq : topologicalKrullDim (f.fiber q) =
      topologicalKrullDim (Spec ((Spec (.of A)).residueField q)) :=
    IsHomeomorph.topologicalKrullDim_eq e.hom
      (Scheme.homeoOfIso e).isHomeomorph
  rw [heq]
  have hdim : topologicalKrullDim (Spec ((Spec (.of A)).residueField q)) =
      ((0 : ℕ) : WithBot ℕ∞) := by
    let eK : Spec ((Spec (.of A)).residueField q) ≅
        Spec (.of q.asIdeal.ResidueField) :=
      Scheme.Spec.mapIso (Scheme.Spec.residueFieldIso (.of A) q).symm.op
    calc
      topologicalKrullDim (Spec ((Spec (.of A)).residueField q)) =
          topologicalKrullDim (Spec (.of q.asIdeal.ResidueField)) :=
        IsHomeomorph.topologicalKrullDim_eq eK.hom
          (Scheme.homeoOfIso eK).isHomeomorph
      _ = ((0 : ℕ) : WithBot ℕ∞) :=
        topologicalKrullDim_spec_field (k := q.asIdeal.ResidueField)
  rw [hdim]

/-- Construct the exceptional-family input from the usual geometric
resolution data.  In particular, the punctured-fibre dimension bound is
derived, not assumed. -/
theorem of_punctured_fibre_isomorphisms
    (proj : HasProjectiveEmbedding A X)
    (closed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (haway : PuncturedFibreIsomorphisms f)
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A}) :
    ExceptionalFamily f E := by
  refine ⟨proj, closed, ?_, support⟩
  intro q hq
  exact fibre_dim_zero_of_punctured_iso f haway q hq


/-- Construct the exceptional-family record from a projective resolution
which is an isomorphism over the punctured spectrum. -/
theorem of_projective_punctured_restriction
    (hproj : IsProjectiveMorphism f)
    (hIso : IsIso (f ∣_ puncturedSpectrum A))
    (closed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A}) : ExceptionalFamily f E := by
  let proj : HasProjectiveEmbedding A X :=
    hasProjectiveEmbedding_of_isProjectiveMorphism f hproj
  let haway : PuncturedFibreIsomorphisms f :=
    PuncturedFibreIsomorphisms.of_isIso_restrict f hIso
  exact of_punctured_fibre_isomorphisms f E proj closed haway support

/-- The closed-fibre dimension bound follows when the Cartier components
exhaust the exceptional fibre: it is a finite closed union of projective
lines. -/
theorem of_projective_resolution_components
    {K : Type u} [Field K] {ρ : K →+* A}
    {M : QHD.Numerical.Intersection ι} {Y : ι → EmbeddedLine ρ f}
    (hproj : IsProjectiveMorphism f)
    (hIso : IsIso (f ∣_ puncturedSpectrum A))
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (D : CartierConfiguration Y E M) : ExceptionalFamily f E := by
  have hclosed := closed_fibre_dim_le_one_of_exceptional_support
    (f := f) (E := E) D support
  exact of_projective_punctured_restriction f E hproj hIso hclosed support

end ExceptionalFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.ExceptionalFamily.fibre_dim_zero_of_punctured_iso
#print axioms QHD.StacksBridge.ExceptionalFamily.of_punctured_fibre_isomorphisms
