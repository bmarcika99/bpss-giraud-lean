import QHD.StacksBridge.RelativeTangentClosedDerivations
import QHD.StacksBridge.RelativeTangentFamily
import QHD.StacksBridge.AffineExactness
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal

/-! # The canonical short exact sequence on a Cartier fibre

A regular equation suffices for injectivity of the closed-fibre tangent
comparison. This is not a flat base-change theorem: the cokernel can be
nonzero. Construct that cokernel using the actual canonical comparison.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Divisors Stacks.ModuleStalkSpecialization
open QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000

variable {X X' S S' : Scheme.{u}}

/-- The kernel of reduction vanishes after restriction to the Cartier
fibre. No smoothness of the ambient scheme is required. -/
theorem relativeTangentBaseChange_injective_on_regular_affine
    (i : X' ⟶ X) [IsClosedImmersion i] (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    {U : X.Opens} (hU : IsAffineOpen U) (t : Γ(X,U)) (reg : IsRegular t)
    (hk : RingHom.ker (i.app U).hom = Ideal.span {t}) :
    Function.Injective ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)) := by
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  let F := relativeTangentSheaf p
  let c := relativeTangentBaseChangeMap i p' p g h
  let V := i ⁻¹ᵁ U
  let e := affineDualSections p.relativeDifferentials hU
  have hz (z : Γ((Scheme.Modules.pullback i).obj F,V)) (hz : c.app V z = 0) : z = 0 := by
    obtain ⟨s,rfl⟩ := fibreUnitSection_surjective i F hU z
    have hv (w : Γ(p.relativeDifferentials,U)) : e s w ∈ Ideal.span {t} := by
      rw [← hk, RingHom.mem_ker]
      have he := relativeTangentBaseChange_eval i p' p g h U s w
      change tangentEvaluation p' V (c.app V (fibreUnitSection i F U s))
        (fibreDifferentialSection i p' p g h U w) = i.app U (e s w) at he
      rw [hz] at he
      have hzero : tangentEvaluation p' V 0 (fibreDifferentialSection i p' p g h U w) = 0 := by
        change (OpenCech.LinePairing.evaluate p'.relativeDifferentials
          (structureModule X') V 0) _ = 0
        rw [map_zero, LinearMap.zero_apply]
      exact he.symm.trans hzero
    obtain ⟨l,hl⟩ := linearFunctional_divide t reg (e s) hv
    let s' := e.symm l
    have hdiv : s = t • s' := by
      apply e.injective
      change e s = e (t • e.symm l)
      rw [e.map_smul, e.apply_symm_apply]
      exact hl
    have ht : i.app U t = 0 := by
      change t ∈ RingHom.ker (i.app U).hom
      rw [hk]
      exact Ideal.mem_span_singleton.mpr (dvd_refl _)
    rw [hdiv, fibreUnitSection_smul, ht, zero_smul]
  intro x y he
  have hxy : c.app V (x - y) = 0 := by
    rw [map_sub, he, sub_self]
  exact sub_eq_zero.mp (hz (x - y) hxy)

/-- Checking injectivity on any affine neighbourhood of every point
suffices for a morphism between quasi-coherent modules. -/
theorem mono_of_affine_neighbourhoods {F G : X.Modules}
    [F.IsQuasicoherent] [G.IsQuasicoherent] (a : F ⟶ G)
    (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧
      Function.Injective (a.app U)) : CategoryTheory.Mono a := by
  let γ : (F : _root_.SheafOfModules.{u} X.ringCatSheaf) ⟶ G := a
  change CategoryTheory.Mono γ
  apply (AlgebraicGeometry.SheafOfModules.mono_iff_injective_stalkMap γ).mpr
  intro x
  obtain ⟨U,hU,hx,hi⟩ := h x
  letI := sectionsStalkModule F hx
  letI := sectionsStalkModule G hx
  letI := isLocalizedModule_germₗ F hU hx
  letI := isLocalizedModule_germₗ G hU hx
  change Function.Injective (ExactSections.stalkOver a hx)
  rw [ExactSections.localized a hU hx]
  exact IsLocalizedModule.map_injective (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
    (germₗ F hx) (germₗ G hx) (ExactSections.onRing a U) hi

/-- The closed-fibre tangent comparison for an effective Cartier
immersion is a monomorphism. The Cartier condition is geometric; it
makes no assertion about the tangent sheaf or the defect. -/
theorem relativeTangentBaseChange_mono_of_cartier
    (i : X' ⟶ X) [IsClosedImmersion i] (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [IsLocallyNoetherian X']
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation p']
    (hc : IsEffectiveCartierDivisor i.ker) :
    CategoryTheory.Mono (relativeTangentBaseChangeMap i p' p g h) := by
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (relativeTangentSheaf p').IsCoherent := relativeTangent_coherent p'
  letI : (relativeTangentSheaf p).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : (relativeTangentSheaf p').IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  letI : ((Scheme.Modules.pullback i).obj (relativeTangentSheaf p)).IsQuasicoherent := inferInstance
  refine mono_of_affine_neighbourhoods (relativeTangentBaseChangeMap i p' p g h) ?_
  intro x
  obtain ⟨U,hU,hx,t,hr,he⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor i.ker hc (i x)
  refine ⟨i ⁻¹ᵁ U,hU.preimage i,hx,?_⟩
  have hk : RingHom.ker (i.app U).hom = Ideal.span {t} := by
    rw [i.ker_apply] at he
    exact he
  exact relativeTangentBaseChange_injective_on_regular_affine i p' p g h hU t
    hr hk

namespace SurfaceFamily

variable {K J : Type u} [Field K] [Field J]
  {Y : SurfaceData K} {W : SurfaceData J} (D : SurfaceFamily Y W)

/-- The actual, globally defined obstruction sheaf of the canonical
closed-fibre tangent comparison. Its support is not assumed here. -/
abbrev specialTangentDefect : Y.scheme.Modules := cokernel D.relativeTangent_specialMap

theorem relativeTangent_specialMap_mono [IsLocallyNoetherian D.base]
    [IsClosedImmersion D.specialPoint] (hc : IsEffectiveCartierDivisor D.special.ker) :
    CategoryTheory.Mono D.relativeTangent_specialMap := by
  letI := D.presented
  letI : LocallyOfFinitePresentation Y.base :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) D.specialSquare inferInstance
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : IsLocallyNoetherian Y.scheme := LocallyOfFiniteType.isLocallyNoetherian Y.base
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) D.specialSquare.flip inferInstance
  exact relativeTangentBaseChange_mono_of_cartier D.special Y.base D.morphism
    D.specialPoint D.specialSquare hc

/-- The canonical exact sequence, with the actual cokernel rather than
an a priori identified point-supported sheaf. -/
theorem specialTangentDefect_shortExact [IsLocallyNoetherian D.base]
    [IsClosedImmersion D.specialPoint] (hc : IsEffectiveCartierDivisor D.special.ker) :
    (ShortComplex.mk D.relativeTangent_specialMap
      (cokernel.π D.relativeTangent_specialMap) (cokernel.condition _)).ShortExact := by
  exact ShortComplex.ShortExact.mk'
    (ShortComplex.cokernelSequence_exact D.relativeTangent_specialMap)
    (D.relativeTangent_specialMap_mono hc)
    (inferInstanceAs (CategoryTheory.Epi (cokernel.π D.relativeTangent_specialMap)))

end SurfaceFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.relativeTangentBaseChange_injective_on_regular_affine
#print axioms QHD.StacksBridge.mono_of_affine_neighbourhoods
#print axioms QHD.StacksBridge.relativeTangentBaseChange_mono_of_cartier
#print axioms QHD.StacksBridge.SurfaceFamily.relativeTangent_specialMap_mono
#print axioms QHD.StacksBridge.SurfaceFamily.specialTangentDefect_shortExact
