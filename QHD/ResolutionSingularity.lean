import QHD.ExceptionalCanonical
import QHD.StacksBridge.WedgeDivisor

/-! # The singularity of the contracted point

Two generators of the maximal ideal would give an integral exceptional
representative of the canonical class. Adjunction and numerical
rationality rule this out before introducing a deformation.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A] [IsLocalRing A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- The bound uses neither a smoothing nor the two-node hypothesis. -/
theorem embedding_dimension_of_projective_resolution [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (rat : M.RationalNumerical) :
    3 ≤ (IsLocalRing.maximalIdeal A).spanFinrank := by
  by_contra! h
  obtain ⟨hd,i,_⟩ := abc_diagonal_bounds b a
  obtain ⟨x,y,_,gen⟩ := small_embedding_dimension_differentials (C i) (by omega)
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    resolution_cotangent_rank_two b a proj iso H rat
  obtain ⟨Y,V,⟨D⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  have snc := Crossings.transverse D i hd (b.realized_tree a).isAcyclic a.simple
  obtain ⟨invK,hn⟩ := canonical_not_exceptional_of_projective_resolution b a proj iso H rat
  obtain ⟨T,_,he⟩ := Wedge.canonical_class snc i r iso invK gen
  apply hn T
  simpa only [CartierConfiguration.cycleClass] using he

/-- The precise cotangent-space inequality used in FibreData, for any
coefficient-preserving retraction, follows from the resolution. -/
theorem cotangent_bound_of_projective_resolution [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (rat : M.RationalNumerical) (q : A →ₐ[K] K) :
    3 ≤ Module.finrank K (Point.ideal q).Cotangent := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  rw [cotangent_finrank_of_point q]
  exact embedding_dimension_of_projective_resolution b a proj iso H rat

variable {B : Type u} [CommRing B] [Algebra K B] {π : B →ₐ[K] A}
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

/-- Flat-parameter obstruction with no point or singularity input. -/
theorem no_qhd_fundamental_cycle_of_projective_smoothing
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R B] [Module.Flat R B]
    [Algebra.EssFiniteType K B] (s : R) (hs : s ≠ 0) (onto : Function.Surjective π)
    (cut : RingHom.ker π.toRingHom = Ideal.span {algebraMap R B s})
    (coords : LocalCoordinates K (algebraMap R B s))
    (U : FamilyComparison onto (algebraMap R B s) ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : Algebra.EssFiniteType K A := Algebra.EssFiniteType.of_surjective π onto
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  have rat := (M.rational_iff_runLaufer hc test).mpr rfl
  have sing := embedding_dimension_of_projective_resolution b a proj iso H rat
  exact no_qhd_fundamental_cycle_of_flat_parameter b a proj iso H nodes i steps test
    s hs onto cut sing coords U disk

end QHD.StacksBridge
