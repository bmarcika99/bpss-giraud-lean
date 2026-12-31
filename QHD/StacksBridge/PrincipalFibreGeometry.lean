import QHD.StacksBridge.RelativeTangentDefectSupport
import StacksFrontier.AlgebraicGeometry.DivisorFlatPullback.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber

/-! # Principal fibres and the relative smooth locus -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Divisors QHD.Deformation

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000

variable {X Y S S' : Scheme.{u}} (i : Y ⟶ X) (p' : Y ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g)

/- A scheme-theoretic pullback, including the multiplicity of the parameter. -/
include h in
theorem principal_fibre_ideal [IsAffine S] [IsClosedImmersion g]
    (t : Γ(S,⊤)) (cut : RingHom.ker g.appTop.hom = Ideal.span {t})
    {U : X.Opens} (hU : IsAffineOpen U) :
    i.ker.ideal ⟨U,hU⟩ = Ideal.span {(p.appLE ⊤ U le_top).hom t} := by
  have he : i.ker = g.ker.comap p := by
    rw [← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom,h.isoPullback_hom_fst]
  let V : S.affineOpens := ⟨⊤,isAffineOpen_top S⟩
  have hg : g.ker.ideal V = Ideal.span {t} := (Scheme.Hom.ker_apply g V).trans cut
  rw [he,Stacks.IdealSheaf.ideal_comap_appLE g.ker p V ⟨U,hU⟩ le_top,hg,
    Ideal.map_span,Set.image_singleton] <;> rfl

theorem regular_parameter_on_affine [IsAffine S] [Flat p] [IsDomain Γ(S,⊤)]
    (t : Γ(S,⊤)) (ht : t ≠ 0) {U : X.Opens} (hU : IsAffineOpen U) :
    IsRegular ((p.appLE ⊤ U le_top).hom t) := by
  letI : Algebra Γ(S,⊤) Γ(X,U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  letI : Module.Flat Γ(S,⊤) Γ(X,U) := p.flat_appLE (isAffineOpen_top S) hU le_top
  have hr : IsRegular t := ⟨fun _ _ h => mul_left_cancel₀ ht h,fun _ _ h => mul_right_cancel₀ ht h⟩
  have hs := Module.Flat.isSMulRegular_of_isRegular (M := Γ(X,U)) hr
  have hl : IsLeftRegular ((p.appLE ⊤ U le_top).hom t) := by
    intro a b hab
    apply hs
    change t • a = t • b
    rw [Algebra.smul_def,Algebra.smul_def]
    exact hab
  exact (Commute.isRegular_iff fun b => mul_comm ((p.appLE ⊤ U le_top).hom t) b).mpr hl

include h in
theorem cartier_of_principal_fibre [IsAffine S] [IsClosedImmersion g] [Flat p]
    [IsDomain Γ(S,⊤)] (t : Γ(S,⊤)) (ht : t ≠ 0)
    (cut : RingHom.ker g.appTop.hom = Ideal.span {t}) :
    IsEffectiveCartierDivisor i.ker := by
  apply isEffectiveCartierDivisor_of_forall_exists_affineOpen
  intro x
  obtain ⟨_,⟨U,hU,rfl⟩,hxU,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U,hU,hxU,_,regular_parameter_on_affine p t ht hU,
    principal_fibre_ideal i p' p g h t cut hU⟩

include h in
theorem affine_specialFibre [IsAffine S] [IsClosedImmersion g] [Flat p]
    [IsDomain Γ(S,⊤)] (t : Γ(S,⊤)) (ht : t ≠ 0)
    (cut : RingHom.ker g.appTop.hom = Ideal.span {t})
    {U : X.Opens} (hU : IsAffineOpen U)
    {K : Type u} [Field K] [Algebra K Γ(X,U)] [Algebra K Γ(Y,i ⁻¹ᵁ U)]
    (q : Γ(X,U) →ₐ[K] Γ(Y,i ⁻¹ᵁ U)) (hq : ∀ b, q b = i.app U b) :
    SpecialFibre q ((p.appLE ⊤ U le_top).hom t) := by
  letI : IsClosedImmersion i :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) h.flip inferInstance
  refine ⟨?_,?_,(regular_parameter_on_affine p t ht hU).left⟩
  · intro c
    obtain ⟨b,hb⟩ := i.app_surjective U hU c
    exact ⟨b,(hq b).trans hb⟩
  · intro b
    have e := principal_fibre_ideal i p' p g h t cut hU
    rw [Scheme.Hom.ker_apply] at e
    rw [hq]
    change b ∈ RingHom.ker (i.app U).hom ↔ _
    rw [e,Ideal.mem_span_singleton] <;> rfl

/-- Smoothness at every point of an affine chart is enough, even if the
family is singular elsewhere. -/
theorem formallySmooth_affine_of_subset [LocallyOfFinitePresentation p] [IsAffine S]
    {U : X.Opens} (hU : IsAffineOpen U) (hu : U ≤ p.smoothLocus) :
    letI : Algebra Γ(S,⊤) Γ(X,U) := (p.appLE ⊤ U le_top).hom.toAlgebra
    Algebra.FormallySmooth Γ(S,⊤) Γ(X,U) := by
  have := p.finitePresentation_appLE (isAffineOpen_top S) hU le_top
  algebraize [(p.appLE ⊤ U le_top).hom]
  apply Algebra.smoothLocus_eq_univ_iff.mp
  apply Set.eq_univ_iff_forall.mpr
  intro a
  have ha : hU.fromSpec a ∈ U :=
    (hU.range_fromSpec ▸ Set.mem_range_self a : hU.fromSpec a ∈ (U : Set X))
  have e : hU.primeIdealOf ⟨hU.fromSpec a,ha⟩ = a :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨hU.fromSpec a,ha⟩)
  have he := (formallySmooth_stalkMap_iff (f := p) ⊤ (isAffineOpen_top S) U hU le_top ha).mp
    (Scheme.Hom.mem_smoothLocus.mp (hu ha))
  rwa [e] at he

theorem cotangent_neighbourhoods_of_smoothLocus [IsClosedImmersion i] [IsAffine S]
    [LocallyOfFinitePresentation p] (x : Y) (hs : ∀ y, y ≠ x → i y ∈ p.smoothLocus) :
    ProjectiveCotangentNeighbourhoods i p x := by
  apply projectiveCotangentNeighbourhoods_of_smoothCharts
  intro W y hy hn
  let V : X.Opens := ⟨(i '' (W : Set Y)ᶜ)ᶜ,
    (i.isClosedEmbedding.isClosedMap _ W.isOpen.isClosed_compl).isOpen_compl⟩
  have hyV : i y ∈ V := by
    rintro ⟨z,hz,he⟩
    obtain rfl := i.isClosedEmbedding.injective he
    exact hz hy
  have hm : i y ∈ V ⊓ p.smoothLocus := ⟨hyV,hs y hn⟩
  obtain ⟨_,⟨U,hU,rfl⟩,hyU,hUV⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hm (V ⊓ p.smoothLocus).isOpen
  refine ⟨U,⊤,le_top,hU,isAffineOpen_top S,hyU,?_,
    formallySmooth_affine_of_subset p hU (fun _ hz => (hUV hz).2)⟩
  intro z hz
  by_contra hzw
  exact (hUV hz).1 ⟨z,hzw,rfl⟩

/-- The open need not contain the point i(x). Fibrewise smoothness is
required on this open over *all* base points. -/
theorem cotangent_neighbourhoods_of_smoothFibres [IsClosedImmersion i] [IsAffine S]
    [LocallyOfFinitePresentation p] [Flat p] (x : Y) (O : X.Opens)
    (ho : ∀ y, y ≠ x → i y ∈ O)
    (hs : ∀ s, Smooth ((O.ι ≫ p).fiberToSpecResidueField s)) :
    ProjectiveCotangentNeighbourhoods i p x := by
  letI : Smooth (O.ι ≫ p) := Smooth.of_smooth_fiberToSpecResidueField _ hs
  apply cotangent_neighbourhoods_of_smoothLocus i p x
  intro y hn
  have he : O.ι ⁻¹ᵁ p.smoothLocus = ⊤ := by
    rw [Scheme.Hom.preimage_smoothLocus_eq,Scheme.Hom.smoothLocus_eq_top]
  exact (show (⟨i y,ho y hn⟩ : O) ∈ O.ι ⁻¹ᵁ p.smoothLocus by rw [he]; exact Set.mem_univ _)

end QHD.StacksBridge
