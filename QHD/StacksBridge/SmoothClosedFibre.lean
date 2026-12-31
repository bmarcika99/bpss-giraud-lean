import QHD.StacksBridge.ParameterOrigin

/-! # Tangent comparison for a smooth closed member of the family

The comparison fibre can be an actual closed member over the ground
field, even though its point morphism is not flat. The calculation uses
smoothness only along that member. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Divisors Stacks.ModuleStalkSpecialization
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000

variable {X Y S S' : Scheme.{u}}

theorem epi_of_affine_neighbourhoods {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (a : F ⟶ G)
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Function.Surjective (a.app U)) : Epi a := by
  let γ : (F : _root_.SheafOfModules.{u} X.ringCatSheaf) ⟶ G := a
  apply (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap γ).mpr
  intro x
  obtain ⟨U,hU,hx,hs⟩ := h x
  letI := sectionsStalkModule F hx
  letI := sectionsStalkModule G hx
  letI := isLocalizedModule_germₗ F hU hx
  letI := isLocalizedModule_germₗ G hU hx
  change Function.Surjective (ExactSections.stalkOver a hx)
  rw [ExactSections.localized a hU hx]
  exact IsLocalizedModule.map_surjective (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (germₗ F hx) (germₗ G hx) (ExactSections.onRing a U) hs

theorem smooth_member_isIso (i : Y ⟶ X) [IsClosedImmersion i] (p' : Y ⟶ S')
    (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsAffine S] [IsLocallyNoetherian X] [IsLocallyNoetherian Y]
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation p']
    (hc : IsEffectiveCartierDivisor i.ker) (hs : ∀ y, i y ∈ p.smoothLocus) :
    IsIso (relativeTangentBaseChangeMap i p' p g h) := by
  letI := relativeTangentBaseChange_mono_of_cartier i p' p g h hc
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (relativeTangentSheaf p').IsCoherent := relativeTangent_coherent p'
  letI : (relativeTangentSheaf p).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : (relativeTangentSheaf p').IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : ((Scheme.Modules.pullback i).obj (relativeTangentSheaf p)).IsQuasicoherent :=
    inferInstance
  letI : Epi (relativeTangentBaseChangeMap i p' p g h) := by
    apply epi_of_affine_neighbourhoods
    intro y
    obtain ⟨_,⟨U,hU,rfl⟩,hy,hu⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (hs y) p.smoothLocus.isOpen
    exact ⟨i ⁻¹ᵁ U,hU.preimage i,hy,relativeTangentBaseChange_surjective_of_projective
      i p' p g h hU (relativeCotangent_projective_of_formallySmooth p hU
        (isAffineOpen_top S) le_top (formallySmooth_affine_of_subset p hU hu))⟩
  exact isIso_of_mono_of_epi _

/-- Descend to the PID before choosing a generator. -/
theorem ParameterOrigin.principal {K : Type u} [Field K]
    [Algebra K Γ(S,⊤)] [Algebra (Polynomial K) Γ(S,⊤)]
    {g : Spec (.of K) ⟶ S} (o : ParameterOrigin g) (I : Ideal Γ(S,⊤)) :
    ∃ r : Γ(S,⊤), I = Ideal.span {r} := by
  let j := algebraMap (Polynomial K) Γ(S,⊤)
  letI := o.localized
  obtain ⟨f,hf⟩ := IsPrincipalIdealRing.principal (I.comap j)
  have he : I.comap j = Ideal.span {f} := hf
  refine ⟨j f,le_antisymm ?_ ?_⟩
  · intro r hr
    obtain ⟨⟨b,s⟩,hb⟩ := IsLocalization.surj o.denominators r
    change r * j s.val = j b at hb
    have hm : b ∈ I.comap j := by
      change j b ∈ I
      rw [← hb,mul_comm]
      exact I.mul_mem_left _ hr
    rw [he,Ideal.mem_span_singleton] at hm
    obtain ⟨c,hc⟩ := hm
    rw [Ideal.mem_span_singleton]
    refine ⟨IsLocalization.mk' Γ(S,⊤) c s,(IsLocalization.map_units Γ(S,⊤) s).mul_left_inj.mp ?_⟩
    change r * j s.val = j f * IsLocalization.mk' Γ(S,⊤) c s *
      algebraMap (Polynomial K) Γ(S,⊤) s.val
    rw [hb,hc,map_mul,mul_assoc,IsLocalization.mk'_spec]
  · apply Ideal.span_le.mpr
    intro r hr
    have er : r = j f := Set.mem_singleton_iff.mp hr
    rw [er]
    change f ∈ I.comap j
    rw [he,Ideal.mem_span_singleton]

namespace SurfaceFamily

variable {K J : Type u} [Field K] [Field J] {Y : SurfaceData K} {W : SurfaceData J}
    (D : SurfaceFamily Y W)

/-- The name genericPoint is a field of SurfaceFamily. In the second
case it denotes a closed member contained in the smooth open O. -/
def ComparisonMember (O : D.total.Opens) : Prop :=
  Flat D.genericPoint ∨ (IsClosedImmersion D.genericPoint ∧ ∀ w, D.general w ∈ O)

variable [Algebra K Γ(D.base,⊤)] [Algebra (Polynomial K) Γ(D.base,⊤)]
    [IsAffine D.base] [IsDedekindDomain Γ(D.base,⊤)] [IsLocallyNoetherian D.base]

theorem comparisonMember_tangent (o : ParameterOrigin D.specialPoint)
    (O : D.total.Opens) (member : D.ComparisonMember O)
    (hs : ∀ s, Smooth ((O.ι ≫ D.morphism).fiberToSpecResidueField s)) :
    Nonempty ((Scheme.Modules.pullback D.general).obj D.relativeTangent ≅ tangentSheaf W.base) := by
  by_cases hf : Flat D.genericPoint
  · letI := hf
    exact ⟨D.relativeTangent_generic⟩
  obtain ⟨hg,ho⟩ := Or.resolve_left member hf
  letI := hg
  letI := D.presented
  letI := D.flat
  letI : IsClosedImmersion D.general :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) D.genericSquare.flip inferInstance
  letI : LocallyOfFinitePresentation W.base :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) D.genericSquare inferInstance
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : IsLocallyNoetherian W.scheme := LocallyOfFiniteType.isLocallyNoetherian W.base
  obtain ⟨t,ht⟩ := o.principal (RingHom.ker D.genericPoint.appTop.hom)
  have hn : t ≠ 0 := by
    intro h
    have hk : RingHom.ker D.genericPoint.appTop.hom = ⊥ := by simpa [h] using ht
    letI : IsIso D.genericPoint := IsClosedImmersion.isIso_of_injective_of_isAffine
      (f := D.genericPoint) ((RingHom.injective_iff_ker_eq_bot D.genericPoint.appTop.hom).mpr hk)
    exact hf inferInstance
  have hc := cartier_of_principal_fibre D.general W.base D.morphism D.genericPoint
    D.genericSquare t hn ht
  letI : Smooth (O.ι ≫ D.morphism) := Smooth.of_smooth_fiberToSpecResidueField _ hs
  have he : O.ι ⁻¹ᵁ D.morphism.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  have hv (w) : D.general w ∈ D.morphism.smoothLocus :=
    (show (⟨D.general w,ho w⟩ : O) ∈ O.ι ⁻¹ᵁ D.morphism.smoothLocus by rw [he]; trivial)
  letI := smooth_member_isIso D.general W.base D.morphism D.genericPoint D.genericSquare hc hv
  exact ⟨asIso (relativeTangentBaseChangeMap D.general W.base D.morphism
    D.genericPoint D.genericSquare)⟩

end SurfaceFamily
end QHD.StacksBridge
