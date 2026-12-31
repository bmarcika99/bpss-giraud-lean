import QHD.StacksBridge.FamilyStalkParameter
import QHD.StacksBridge.RelativeTangentDefectStalkBridge
import QHD.StacksBridge.SmoothClosedFibre

/-! # The tangent Euler jump at the singular stalk

The local lifting quotient is formed with the stalk map of the given
closed immersion. The affine comparison is used before localization.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open QHD.StacksBridge.OpenCech QHD.Deformation
open Stacks.Divisors
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.SurfaceFamily.StalkParameter

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000

variable {K J : Type u} [Field K] [Field J] {Y : SurfaceData K} {W : SurfaceData J}
    {D : SurfaceFamily Y W} {x : Y.scheme}
    [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [Algebra K (Y.scheme.presheaf.stalk x)] [Algebra K (D.ambientLocal x)]
    (P : D.StalkParameter x)
    [IsScalarTower K (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)] [IsLocallyNoetherian D.base]

theorem local_global (hx : IsClosed ({x} : Set Y.scheme))
    (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x)
    (t : D.ambientLocal x)
    (ht : t = D.total.presheaf.germ ⊤ (D.special x) trivial
      (D.morphism.appTop (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X))) :
    Algebra.EssFiniteType K (D.ambientLocal x) ∧
    Algebra.EssFiniteType K (Y.scheme.presheaf.stalk x) ∧
    SpecialFibre P.quotient t ∧
    Nonempty (surfaceH Y.base 0 D.specialTangentDefect ≃ₗ[K] liftingQuotient P.quotient t) := by
  letI := D.presented
  letI := P.point.closed
  letI := P.point.localized
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) D.specialSquare.flip inferInstance
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : CategoryTheory.Mono
      (relativeTangentBaseChangeMap D.special Y.base D.morphism D.specialPoint D.specialSquare) :=
    D.relativeTangent_specialMap_mono P.cartier
  obtain ⟨_,⟨U,hU,rfl⟩,hu,_⟩ :=
    D.total.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (D.special x)) isOpen_univ
  let V := D.special ⁻¹ᵁ U
  let hV : IsAffineOpen V := hU.preimage D.special
  let b : U := ⟨D.special x,hu⟩
  let a : V := ⟨x,hu⟩
  letI : Algebra K Γ(D.total,U) :=
    ((D.morphism.appLE ⊤ U le_top).hom.comp (algebraMap K Γ(D.base,⊤))).toAlgebra
  letI : Algebra K Γ(Y.scheme,V) := sectionAlgebra (RingHom.id K) Y.base V
  obtain ⟨q,hq,E,hT,hC,hb,ha⟩ := P.chart_data hU hu
  letI : Algebra.EssFiniteType K Γ(D.total,U) := hT
  letI : Algebra.EssFiniteType K Γ(Y.scheme,V) := hC
  letI : IsNoetherianRing Γ(D.total,U) := Algebra.EssFiniteType.isNoetherianRing K _
  letI : IsNoetherianRing Γ(Y.scheme,V) := Algebra.EssFiniteType.isNoetherianRing K _
  letI : Module.FinitePresentation Γ(D.total,U) (KaehlerDifferential K Γ(D.total,U)) :=
    Module.finitePresentation_of_finite _ _
  letI : Module.FinitePresentation Γ(Y.scheme,V) (KaehlerDifferential K Γ(Y.scheme,V)) :=
    Module.finitePresentation_of_finite _ _
  letI := D.total.presheaf.algebra_section_stalk b
  letI := Y.scheme.presheaf.algebra_section_stalk a
  letI := hU.isLocalization_stalk b
  letI := hV.isLocalization_stalk a
  letI : IsScalarTower K Γ(D.total,U) (D.ambientLocal x) := IsScalarTower.of_algebraMap_eq hb
  letI : IsScalarTower K Γ(Y.scheme,V) (Y.scheme.presheaf.stalk x) := IsScalarTower.of_algebraMap_eq ha
  letI : Algebra.EssFiniteType Γ(D.total,U) (D.ambientLocal x) :=
    Algebra.EssFiniteType.of_isLocalization _ (hU.primeIdealOf b).asIdeal.primeCompl
  letI : Algebra.EssFiniteType K (D.ambientLocal x) :=
    Algebra.EssFiniteType.comp K Γ(D.total,U) (D.ambientLocal x)
  have hc := sectionAlgebra_overBase (RingHom.id K) Y.base V
  obtain ⟨e,_⟩ := affine_parameter_defect D.special Y.base D.morphism D.specialPoint
    D.specialSquare P.point.denominators hU (fun _ => rfl) hc q hq E.onto
  have supp := D.specialTangentDefect_supportedAt P.cartier x charts
  obtain ⟨L,φ,_⟩ := pointSupported_liftingQuotient D.special Y.base D.specialTangentDefect
    x hx supp hU hu hc q hq E P.quotient (D.special.germ_stalkMap_apply U x hu)
    (D.specialTangentDefect_sections_on_neighbourhood P.cartier x hx charts V hu) e
  let r := algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X
  have eq : t = algebraMap Γ(D.total,U) (D.ambientLocal x)
      ((D.morphism.appLE ⊤ U le_top).hom r) :=
    ht.trans (D.total.presheaf.germ_res_apply (homOfLE (le_top : U ≤ ⊤))
      (D.special x) hu (D.morphism.appTop r)).symm
  rw [eq]
  exact ⟨inferInstance,Algebra.EssFiniteType.of_surjective P.quotient L.onto,L,⟨φ⟩⟩

/-- This conclusion uses the actual global tangent sheaf and actual
stalk quotient. The open O is not required to contain the singularity. -/
theorem jump (hx : IsClosed ({x} : Set Y.scheme))
    (O : D.total.Opens) (member : D.ComparisonMember O)
    (ho : ∀ y, y ≠ x → D.special y ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s))
    (t : D.ambientLocal x)
    (ht : t = D.total.presheaf.germ ⊤ (D.special x) trivial
      (D.morphism.appTop (algebraMap (Polynomial K) Γ(D.base,⊤) Polynomial.X)))
    (eη : tangentSheaf W.base ≅ W.tangent) :
    Algebra.EssFiniteType K (D.ambientLocal x) ∧
    Algebra.EssFiniteType K (Y.scheme.presheaf.stalk x) ∧
    SpecialFibre P.quotient t ∧ FiniteDimensional K (liftingQuotient P.quotient t) ∧
    surfaceEuler Y.base (tangentSheaf Y.base) =
      W.chiT + Module.finrank K (liftingQuotient P.quotient t) := by
  letI := D.flat
  letI := D.presented
  letI := P.point.closed
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) D.specialSquare.flip inferInstance
  have charts := cotangent_neighbourhoods_of_smoothFibres D.special D.morphism x O ho hs
  obtain ⟨hB,hA,E,⟨φ⟩⟩ := P.local_global hx charts t ht
  obtain ⟨general⟩ := D.comparisonMember_tangent P.point O member hs
  letI := D.specialProper
  letI : LocallyOfFinitePresentation Y.base :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) D.specialSquare inferInstance
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.base
  letI : D.relativeTangent.IsCoherent := relativeTangent_coherent D.morphism
  letI : D.relativeTangent.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : (tangentSheaf Y.base).IsCoherent := relativeTangent_coherent Y.base
  let F := (Scheme.Modules.pullback D.special).obj D.relativeTangent
  letI : F.IsQuasicoherent := inferInstance
  letI : CategoryTheory.Mono D.relativeTangent_specialMap := D.relativeTangent_specialMap_mono P.cartier
  letI : F.IsCoherent := Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono
    D.relativeTangent_specialMap
  obtain ⟨hf,he⟩ := (D.specialTangentDefect_pointQuotient P.cartier x hx charts).euler
    (surface_finite_of_proper Y.base F) (surface_finite_of_proper Y.base (tangentSheaf Y.base))
  have eq : surfaceEuler Y.base F = W.chiT :=
    D.equal_euler D.relativeTangent D.relativeTangent_presented D.relativeTangent_flat
      (Iso.refl F) (general ≪≫ eη)
  rw [eq] at he
  letI : FiniteDimensional K (surfaceH Y.base 0 D.specialTangentDefect) := hf
  rw [φ.finrank_eq] at he
  exact ⟨hB,hA,E,FiniteDimensional.of_injective φ.symm.toLinearMap φ.symm.injective,he⟩

end QHD.StacksBridge.SurfaceFamily.StalkParameter
