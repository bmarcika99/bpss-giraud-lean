import QHD.StacksBridge.ABCCanonicalGeometry
import QHD.StacksBridge.CanonicalTangentJump
import QHD.StacksBridge.SurfaceReplacement
import QHD.StacksBridge.SingularReplacement
import QHD.CanonicalObstruction
import QHD.ResolutionSingularity
import QHD.DiskLifting
import QHD.Deformation.SmoothParameter

/-!
# Constructing the compact comparison from a proper smoothing family

The relative tangent sheaf, its special-fibre defect, the point-supported
quotient, the local identification with the lifting quotient, and both
flat-family Euler equalities are constructed from the family.  Leray,
surface Riemann--Roch, and the common-exterior topological replacement
remain explicit inputs.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Divisors Stacks.AlgebraicGeometry.CoherenceCriteria
open QHD.Numerical QHD.Geometry QHD.Lattice
open QHD.Deformation QHD.Deformation.RationalHomology
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 700000

-- Use the same stalk-instance transparency as CanonicalFamilyObstruction.
attribute [local instance_reducible] SurfaceData.ofProper SurfaceData.ofProperTangent

attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

/-! ## Resolution-side tangent restriction -/

section ResolutionSide

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

/-- The global normal/tangent exact sequence is already contained in the
normal-equation presentation used to define the logarithmic sheaf.  This
recovers the `TangentRestriction` required by the canonical obstruction;
it is not the special-fibre tangent map of a smoothing. -/
noncomputable def LineFrameGeometry.tangentRestriction
    {D : OpenCech.TangentCharts C E M V} (G : LineFrameGeometry D H) :
    TangentRestriction C M G.logSheaf
      (tangentSheaf (resolutionOver (algebraMap K A) f))
      (normalSum C M) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsCoherent :=
    Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangentSheaf (resolutionOver (algebraMap K A) f)).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  let N := D.ambient.equations G.snc
  exact N.presentation.restriction

end ResolutionSide


/-! ## The local obstruction inputs supplied by resolution and smoothness -/

section SingularFrame

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    [Algebra ℚ K] [CharZero K] [IsLocalRing A] [IsNoetherianRing A]
    [Algebra.EssFiniteType K A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData}
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- The singular frame required by the local smoothing obstruction is
constructed from an actual ABC resolution.  The ABC diagonal bound selects
a component, and the projective-resolution cotangent estimate gives
embedding dimension at least three at its base point. -/
noncomputable def singularFrame_of_ABC_resolution
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M)
    (rat : M.RationalNumerical) :
    SingularFrame K A := by
  let i := Classical.choose (abc_diagonal_bounds b R).2
  let q := (C i).basePoint
  exact Point.singularFrame q
    (cotangent_bound_of_projective_resolution b R proj iso H rat q)


/-- The same singular frame with numerical rationality discharged by the
actual Laufer computation used by the ABC resolution constructor. -/
noncomputable def singularFrame_of_ABC_resolution_of_Laufer
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M)
    {i : ι} {steps : List ι}
    (test : M.runLaufer (basisCycle i) steps = some (-2)) :
    SingularFrame K A := by
  let hc := M.cutConnected_of_connected (b.realized_connected R)
  have rat : M.RationalNumerical := (M.rational_iff_runLaufer hc test).mpr rfl
  exact singularFrame_of_ABC_resolution b R proj iso H rat

end SingularFrame

section SmoothCover

variable {K B : Type u} [Field K] [CommRing B] [Algebra K B]
    [Algebra (Polynomial K) B] [IsScalarTower K (Polynomial K) B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]

/-- The two-coordinate cover used by the obstruction is the cover already
constructed from the smooth-parameter condition. -/
theorem smoothCover_of_smoothParameter
    (h : SmoothParameter K B) :
    SmoothCover K (algebraMap (Polynomial K) B Polynomial.X) :=
  h.cover

end SmoothCover

/-! ## Family-side local comparison and compactification -/

namespace SurfaceFamily.StalkParameter

section FamilySide

variable {K J : Type u} [Field K] [Field J]
    {Y₀ W₀ : Scheme.{u}}
    {y : Y₀ ⟶ Spec (.of K)} {w : W₀ ⟶ Spec (.of J)}
    [IsProper y] [LocallyOfFinitePresentation y]
    [IsProper w] [LocallyOfFinitePresentation w]
    {D : SurfaceFamily (SurfaceData.ofProperTangent y)
      (SurfaceData.ofProperTangent w)}
    {x : Y₀}
    [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [Algebra K (Y₀.presheaf.stalk x)] [Algebra K (D.ambientLocal x)]
    [Algebra (Polynomial K) (D.ambientLocal x)]
    [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)]
    [IsLocallyNoetherian D.base] [Flat D.genericPoint]

abbrev parameter (_P : D.StalkParameter x) : D.ambientLocal x :=
  algebraMap (Polynomial K) (D.ambientLocal x) Polynomial.X

/-- Smoothness of the fibres away from the marked singular point constructs
the projective-cotangent neighbourhoods needed for the local-to-global
lifting-quotient identification. -/
theorem smoothingCotangentNeighbourhoods
    (P : D.StalkParameter x)
    (O : D.total.Opens)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s)) :
    ProjectiveCotangentNeighbourhoods D.special D.morphism x := by
  letI : IsClosedImmersion D.specialPoint := P.point.closed
  letI := D.flat
  letI := D.presented
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      D.specialSquare.flip inferInstance
  exact cotangent_neighbourhoods_of_smoothFibres
    D.special D.morphism x O ho hs

/-- The actual local quotient of the total-space stalk by the central
stalk is a regular principal special fibre. No `SpecialFibre` datum is
assumed independently. -/
theorem specialFibre_of_stalkParameter
    (P : D.StalkParameter x)
    (hx : IsClosed ({x} : Set Y₀))
    (O : D.total.Opens)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop
          (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X))) :
    SpecialFibre P.quotient P.parameter := by
  let charts := P.smoothingCotangentNeighbourhoods O ho hs
  exact (P.local_global hx charts P.parameter ht).2.2.1

/-- Build the compact-surface package from the actual proper flat family.
The only remaining inputs are the two Leray comparisons, the two surface
Riemann--Roch identities, and the common-exterior topological replacement.
All deformation-side sheaves, the point modification, its local
identification, and the flat Euler equalities are constructed here. -/
noncomputable def compactSurfaces_of_stalkParameter
    (P : D.StalkParameter x)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {Z : SurfaceData K} {F : TopCat.{0}}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of (Y₀.presheaf.stalk x)))
    (Ores Tres : X.Modules)
    (hx : IsClosed ({x} : Set Y₀))
    (O : D.total.Opens)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop
          (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (lerayO : LerayEdge y Z.base (structureModule Y₀) Z.functions
      (fieldH (algebraMap K (Y₀.presheaf.stalk x)) f 1 Ores))
    (lerayT : LerayEdge y Z.base (tangentSheaf y) Z.tangent
      (fieldH (algebraMap K (Y₀.presheaf.stalk x)) f 1 Tres))
    (spaces : SingularReplacement ι F)
    (disk : IsDisk F)
    (rrGeneric : (SurfaceData.ofProperTangent w).chiT =
      14 * (SurfaceData.ofProperTangent w).chiO -
        2 * euler4 (spaces.replacement disk.finite
          (disk.2 4 (by decide))).generic)
    (rrResolved : Z.chiT =
      14 * Z.chiO -
        2 * euler4 (spaces.replacement disk.finite
          (disk.2 4 (by decide))).resolved) :
    CompactSurfaces P.quotient P.parameter ι f Ores Tres
      (SurfaceData.ofProperTangent y) Z (SurfaceData.ofProperTangent w) F := by
  letI : IsClosedImmersion D.specialPoint := P.point.closed
  letI := D.flat
  letI := D.presented
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion)
      D.specialSquare.flip inferInstance
  letI : IsLocallyNoetherian D.total :=
    LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : IsLocallyNoetherian Y₀ := LocallyOfFiniteType.isLocallyNoetherian y
  let charts := P.smoothingCotangentNeighbourhoods O ho hs
  let hc := P.cartier
  have hlocal := P.local_global hx charts P.parameter ht
  let relativeSpecial : Y₀.Modules :=
    (Scheme.Modules.pullback D.special).obj D.relativeTangent
  letI : D.relativeTangent.IsCoherent :=
    relativeTangent_coherent D.morphism
  letI : D.relativeTangent.IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : (tangentSheaf y).IsCoherent := relativeTangent_coherent y
  letI : relativeSpecial.IsQuasicoherent := inferInstance
  letI : CategoryTheory.Mono D.relativeTangent_specialMap :=
    D.relativeTangent_specialMap_mono hc
  letI : relativeSpecial.IsCoherent :=
    Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono
      D.relativeTangent_specialMap
  let atPoint :
      surfaceH y 0 D.specialTangentDefect ≃ₗ[K]
        liftingQuotient P.quotient P.parameter :=
    Classical.choice hlocal.2.2.2
  let replacement := spaces.replacement disk.finite (disk.2 4 (by decide))
  exact {
    relativeSpecial := relativeSpecial
    pointSheaf := D.specialTangentDefect
    finiteRelative := surface_finite_of_proper y relativeSpecial
    modification :=
      D.specialTangentDefect_pointQuotient hc x hx charts
    atPoint := atPoint
    lerayO := lerayO
    lerayT := lerayT
    flatO := D.functions (Iso.refl _) (Iso.refl _)
    flatT := D.relativeTangent_equal_euler (Iso.refl relativeSpecial) (Iso.refl _)
    spaces := replacement
    rrGeneric := rrGeneric
    rrResolved := rrResolved
  }

/-- The actual compact comparison is obtained from the constructed
compact-surface package and the already-proved ABC crossing count. -/
noncomputable def compactComparison_of_stalkParameter
    (P : D.StalkParameter x)
    {ι : Type v} [Fintype ι] [DecidableEq ι]
    {M : Intersection ι} {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    {Z : SurfaceData K} {F : TopCat.{0}}
    {X : Scheme.{u}} (f : X ⟶ Spec (.of (Y₀.presheaf.stalk x)))
    (hx : IsClosed ({x} : Set Y₀))
    (O : D.total.Opens)
    (ho : ∀ v, v ≠ x → D.special v ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (ht : P.parameter =
      D.total.presheaf.germ ⊤ (D.special x) trivial
        (D.morphism.appTop
          (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (lerayO : LerayEdge y Z.base (structureModule Y₀) Z.functions
      (fieldH (algebraMap K (Y₀.presheaf.stalk x)) f 1 (structureModule X)))
    (lerayT : LerayEdge y Z.base (tangentSheaf y) Z.tangent
      (fieldH (algebraMap K (Y₀.presheaf.stalk x)) f 1
        (tangentSheaf (resolutionOver (algebraMap K (Y₀.presheaf.stalk x)) f))))
    (spaces : SingularReplacement ι F)
    (disk : IsDisk F)
    (rrGeneric : (SurfaceData.ofProperTangent w).chiT =
      14 * (SurfaceData.ofProperTangent w).chiO -
        2 * euler4 (spaces.replacement disk.finite
          (disk.2 4 (by decide))).generic)
    (rrResolved : Z.chiT =
      14 * Z.chiO -
        2 * euler4 (spaces.replacement disk.finite
          (disk.2 4 (by decide))).resolved) :
    CompactComparison P.quotient P.parameter M f
      (structureModule X) (tangentSheaf
        (resolutionOver (algebraMap K (Y₀.presheaf.stalk x)) f))
      (SurfaceData.ofProperTangent y) Z (SurfaceData.ofProperTangent w)
      (euler4 F) :=
  (P.compactSurfaces_of_stalkParameter f (structureModule X)
    (tangentSheaf (resolutionOver (algebraMap K (Y₀.presheaf.stalk x)) f))
    hx O ho hs ht lerayO lerayT spaces disk rrGeneric rrResolved).comparison b R

end FamilySide
end SurfaceFamily.StalkParameter

end QHD.StacksBridge

#print axioms QHD.StacksBridge.LineFrameGeometry.tangentRestriction
#print axioms QHD.StacksBridge.SurfaceFamily.StalkParameter.specialFibre_of_stalkParameter
#print axioms QHD.StacksBridge.SurfaceFamily.StalkParameter.compactSurfaces_of_stalkParameter
#print axioms QHD.StacksBridge.SurfaceFamily.StalkParameter.compactComparison_of_stalkParameter
