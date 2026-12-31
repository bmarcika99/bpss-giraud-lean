import QHD.StacksBridge.ResolutionTangentDefect
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.TorsionFree
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.HullExtensionUniqueness
import StacksFrontier.AlgebraicGeometry.FibreDimension.AffineChart
import StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.IntegralSchemes
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.RelativeMayerVietoris.Qcoh
import StacksFrontier.AlgebraicGeometry.SectionsColimit.Basic
import StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.Unconditional
import Mathlib.RingTheory.KrullDimension.Field
import QHD.StacksBridge.SurfaceField

/-! # Torsion-freeness of the direct image of the resolution tangent sheaf

For a dominant morphism of integral schemes, the direct image of a torsion-free
quasi-coherent module is torsion free.  On an affine open of the target, a
section of the direct image is a section upstairs.  A nonzero scalar remains
nonzero at the generic point by dominance; since the generic stalk is a field,
its action on the generic stalk of the module is injective.  Torsion-freeness
upstairs then detects the section.

For the resolution tangent sheaf, reflexivity supplies torsion-freeness, and
properness supplies quasi-compactness and quasi-separatedness, hence
quasi-coherence of the direct image.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 500000

/-- A birational morphism between integral schemes is dominant: birationality
identifies the unique generic points, and the integral-scheme dominance
criterion turns this into topological density. -/
theorem isDominant_of_isBirational_integral
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hbir : IsBirational f) : IsDominant f := by
  have hmem : genericPoint X ∈ genericPoints X := by
    simp [genericPoints_eq_singleton]
  have hmaps := hbir.bijOn.mapsTo hmem
  have hη : f (genericPoint X) = genericPoint Y := by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using hmaps
  exact ((AlgebraicGeometry.tfae_isDominant_of_isIntegral f).out 2 1).mp hη

/-- The direct image of a torsion-free quasi-coherent module along a dominant
morphism of integral schemes is torsion free.  The proof is affine-local on the
target and tests sections at the generic point of the source. -/
theorem isTorsionFree_pushforward_of_isDominant
    {X S : Scheme.{u}} [IsIntegral X] [IsIntegral S]
    (f : X ⟶ S) [IsDominant f]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsTorsionFree F)
    [QuasiCompact f] [QuasiSeparated f] :
    IsTorsionFree ((Scheme.Modules.pushforward f).obj F) := by
  letI : ((Scheme.Modules.pushforward f).obj F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent f F
  refine (AlgebraicGeometry.isTorsionFree_iff_forall_isAffineOpen
    ((Scheme.Modules.pushforward f).obj F)).2 ?_
  intro U hU
  letI : IsAffineOpen U := hU
  let V : X.Opens := f ⁻¹ᵁ U
  by_cases hne : Nonempty U
  ·
    letI : IsDomain Γ(S, U) := IsIntegral.component_integral U
    have hηS : genericPoint S ∈ U :=
      (genericPoint_spec S).mem_open_set_iff U.isOpen |>.mpr (by simpa using hne)
    have hηmap : f (genericPoint X) = genericPoint S :=
      ((AlgebraicGeometry.tfae_isDominant_of_isIntegral f).out 1 2).mp
        (inferInstance : IsDominant f)
    have hηX : genericPoint X ∈ V := by
      change f (genericPoint X) ∈ U
      rw [hηmap]
      exact hηS
    have hpre : (V : Set X).Nonempty := ⟨genericPoint X, hηX⟩
    have hinj : Function.Injective (f.appLE U V le_rfl).hom :=
      AlgebraicGeometry.injective_appLE_of_isDominant f le_rfl hpre
    letI : Field (X.presheaf.stalk (genericPoint X)) :=
      inferInstanceAs (Field X.functionField)
    letI : Module (X.presheaf.stalk (genericPoint X))
        (F.presheaf.stalk (genericPoint X)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := X.presheaf) F.val (genericPoint X)
    refine ⟨fun r hr s t hst => ?_⟩
    have hr0 : r ≠ 0 := (isRegular_iff_ne_zero).mp hr
    have happ : (f.appLE U V le_rfl).hom r = f.app U r := by
      simpa [V] using congrArg (fun q => q.hom r)
        (Scheme.Hom.appLE_eq_app (f := f) (U := U))
    let sF : Γ(F, V) := s
    let tF : Γ(F, V) := t
    have hst' : (f.app U r) • sF = (f.app U r) • tF :=
      (Stacks.AlgebraicGeometry.SectionsColimit.pushforward_app_smul f F U r sF).trans
        (hst.trans
          (Stacks.AlgebraicGeometry.SectionsColimit.pushforward_app_smul f F U r tF).symm)
    have hzero : (f.app U r) • (sF - tF) = 0 := by
      rw [smul_sub, hst', sub_self]
    have hcoeff : f.app U r ≠ 0 := by
      intro hz
      exact hr0 (hinj (by simpa using happ.trans hz))
    have hcoeffη : X.presheaf.germ V (genericPoint X) hηX (f.app U r) ≠ 0 := by
      intro hz
      exact hcoeff ((germ_injective_of_isIntegral X (genericPoint X) hηX)
        (hz.trans (map_zero _).symm))
    have hzeroη :
        X.presheaf.germ V (genericPoint X) hηX (f.app U r) •
          F.presheaf.germ V (genericPoint X) hηX (sF - tF) = 0 := by
      calc
        _ = F.presheaf.germ V (genericPoint X) hηX ((f.app U r) • (sF - tF)) :=
          (PresheafOfModules.germ_smul F.val (genericPoint X) V hηX (f.app U r) (sF - tF)).symm
        _ = 0 := by rw [hzero, map_zero]
    have hsectionη : F.presheaf.germ V (genericPoint X) hηX (sF - tF) = 0 :=
      (smul_eq_zero.mp hzeroη).resolve_left hcoeffη
    have hgeneric : Function.Injective (F.presheaf.germ V (genericPoint X) hηX) :=
      AlgebraicGeometry.injective_generic_germ_of_isTorsionFree F hF hηX
    exact sub_eq_zero.mp (hgeneric (hsectionη.trans (map_zero _).symm))
  ·
    have hηnot : genericPoint S ∉ U := by
      intro hη
      exact hne ⟨⟨genericPoint S, hη⟩⟩
    have hsub : Subsingleton Γ((Scheme.Modules.pushforward f).obj F, U) :=
      AlgebraicGeometry.subsingleton_sections_of_notMem_genericPoint
        ((Scheme.Modules.pushforward f).obj F) U hηnot
    exact ⟨fun _ _ _ _ _ => Subsingleton.elim _ _⟩

/-- Properness supplies the quasi-compact and quasi-separated hypotheses
needed for the quasi-coherence theorem for direct images. -/
theorem resolution_tangent_pushforward_isQuasicoherent
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation (ρ ≫ p)] [IsLocallyNoetherian Z]
    [IsProper ρ] :
    ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))).IsQuasicoherent := by
  letI : QuasiCompact ρ :=
    ⟨fun _ _ hU => ρ.isProperMap.isCompact_preimage hU⟩
  letI : QuasiSeparated ρ :=
    ⟨⟨fun _ _ hU =>
      (pullback.diagonal ρ).isClosedEmbedding.isCompact_preimage hU⟩⟩
  let F := tangentSheaf (ρ ≫ p)
  letI : F.IsCoherent := relativeTangent_coherent (ρ ≫ p)
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  exact Stacks.AlgebraicGeometry.RelativeMayerVietoris.pushforward_isQuasicoherent ρ F

/-- The tangent sheaf upstairs is torsion free: it is reflexive as the dual of
the coherent finite-presentation sheaf of relative differentials. -/
theorem resolution_tangent_source_isTorsionFree
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Z] [IsLocallyNoetherian Z] :
    IsTorsionFree (tangentSheaf (ρ ≫ p)) := by
  let F := tangentSheaf (ρ ≫ p)
  have hF : IsReflexive F := tangent_isReflexive (ρ ≫ p)
  exact Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isReflexive F hF

/-- The pushforward tangent sheaf of a proper dominant resolution is torsion
free.  This removes the previously explicit torsion-freeness hypothesis from
the point-supported tangent-defect comparison. -/
theorem resolution_tangent_pushforward_isTorsionFree
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsProper ρ] [IsDominant ρ] :
    IsTorsionFree ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) := by
  let F := tangentSheaf (ρ ≫ p)
  letI : F.IsCoherent := relativeTangent_coherent (ρ ≫ p)
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  have hF : IsTorsionFree F := resolution_tangent_source_isTorsionFree p ρ
  letI : ((Scheme.Modules.pushforward ρ).obj F).IsQuasicoherent :=
    resolution_tangent_pushforward_isQuasicoherent p ρ
  letI : QuasiCompact ρ :=
    ⟨fun _ _ hU => ρ.isProperMap.isCompact_preimage hU⟩
  letI : QuasiSeparated ρ :=
    ⟨⟨fun _ _ hU =>
      (pullback.diagonal ρ).isClosedEmbedding.isCompact_preimage hU⟩⟩
  exact isTorsionFree_pushforward_of_isDominant ρ F hF

/-- Birationality supplies the dominance hypothesis in the preceding
pushforward torsion-freeness theorem. -/
theorem resolution_tangent_pushforward_isTorsionFree_of_isBirational
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) (bir : IsBirational ρ)
    [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsProper ρ] :
    IsTorsionFree ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) := by
  letI : IsDominant ρ := isDominant_of_isBirational_integral ρ bir
  exact resolution_tangent_pushforward_isTorsionFree p ρ

/-- The point-supported tangent-defect conclusion no longer needs an
external quasi-coherence or torsion-freeness assumption on the pushforward:
properness gives quasi-coherence and dominance gives torsion-freeness. -/
theorem resolution_tangent_comparison_mono_and_supportedAt_of_proper
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsProper ρ] (bir : IsBirational ρ)
    (x : Y) (hx : IsClosed ({x} : Set Y))
    (U : Y.Opens)
    (hU : U = (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))
    (away : IsIso (ρ ∣_ U))
    (hη : genericPoint Y ∈ U)
    (f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p)
    (hf : (Scheme.Modules.restrictFunctor U.ι).map f =
      (resolutionTangentRestrictionIso p ρ U away).hom) :
    CategoryTheory.Mono f ∧ PointSectionSupport (cokernel f) x := by
  letI : ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))).IsQuasicoherent :=
    resolution_tangent_pushforward_isQuasicoherent p ρ
  have hF : IsTorsionFree
      ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) :=
    resolution_tangent_pushforward_isTorsionFree_of_isBirational p ρ bir
  exact resolution_tangent_comparison_mono_and_supportedAt
    p ρ x hx U hU away hη f hf hF

/-- For a proper birational resolution of a normal integral surface, the
comparison morphism constructed by depth extension is automatically
monomorphic with cokernel supported at the exceptional point.  The only
remaining local geometric input here is the two-dimensional local-ring
bound at that point. -/
theorem exists_resolution_tangent_comparison_mono_and_supportedAt_of_proper
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsNormal Y] [IsLocallyNoetherian Y]
    [IsIntegral Z] [IsLocallyNoetherian Z]
    [IsProper ρ] (bir : IsBirational ρ)
    (x : Y) (hx : IsClosed ({x} : Set Y))
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens)))
    (hη : genericPoint Y ∈ (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))
    (hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x)) :
    ∃ f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
        tangentSheaf p,
      (Scheme.Modules.restrictFunctor
        (Scheme.Opens.ι (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))).map f =
          (resolutionTangentRestrictionIso p ρ
        (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens) away).hom ∧
      CategoryTheory.Mono f ∧ PointSectionSupport (cokernel f) x := by
  let U : Y.Opens := ⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩
  have hdim' : ∀ y : Y, y ∉ U →
      (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk y) := by
    intro y hy
    have hyx : y = x := by simpa [U] using hy
    subst y
    exact hdim
  obtain ⟨f, hf⟩ :=
    exists_resolution_tangent_comparison_of_normal_surface p ρ U away hdim'
  have hcmp := resolution_tangent_comparison_mono_and_supportedAt_of_proper
    p ρ bir x hx U rfl away hη f hf
  exact ⟨f, hf, hcmp.1, hcmp.2⟩


/-- Proper support of a finite-type quasi-coherent module under a proper map.
This is the input needed to apply the unconditional Stacks coherence theorem
for direct images with proper support. -/
theorem resolution_tangent_pushforward_isCoherent
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (rho : Z ⟶ Y)
    [LocallyOfFinitePresentation (rho ≫ p)]
    [IsLocallyNoetherian Y] [IsLocallyNoetherian Z] [IsProper rho] :
    ((Scheme.Modules.pushforward rho).obj (tangentSheaf (rho ≫ p))).IsCoherent := by
  let F : Z.Modules := tangentSheaf (rho ≫ p)
  letI : F.IsCoherent := relativeTangent_coherent (rho ≫ p)
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : F.IsFiniteType :=
    (Stacks.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent F).2
  have htop : IsProperOver rho ((⊤ : Closeds Z)) := by
    rw [isProperOver_iff_exists_isProper]
    exact ⟨(⊥ : Z.IdealSheafData), Scheme.IdealSheafData.support_bot,
      inferInstance⟩
  let Zsupp : Closeds Z :=
    ⟨SheafOfModules.supp F, SheafOfModules.isClosed_supp F⟩
  have hsupp : IsProperOver rho Zsupp := isProperOver_of_le rho le_top htop
  exact Stacks.AlgebraicGeometry.ProperSupportCoherent.isCoherent_directImage_of_properSupp
    rho F hsupp

/-- Properness of the target and of the resolution makes the direct image
of the resolution tangent sheaf a finite surface-cohomology object.  The
coherence step uses proper support, not an assumed isomorphism with the
target tangent sheaf. -/
theorem resolution_tangent_pushforward_surfaceFinite
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (rho : Z ⟶ Y)
    [IsProper p] [IsProper rho]
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (rho ≫ p)] :
    SurfaceFinite p ((Scheme.Modules.pushforward rho).obj (tangentSheaf (rho ≫ p))) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (rho ≫ p)
  letI : ((Scheme.Modules.pushforward rho).obj (tangentSheaf (rho ≫ p))).IsCoherent :=
    resolution_tangent_pushforward_isCoherent p rho
  exact surface_finite_of_proper p _

/-- A closed point whose local ring has dimension at least two is not the
generic point.  Thus the generic point belongs to the punctured open used
for the resolution comparison. -/
theorem genericPoint_mem_complement_of_local_dim
    {Y : Scheme.{u}} [IsIntegral Y] (x : Y)
    (hx : IsClosed ({x} : Set Y))
    (hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x)) :
    genericPoint Y ∈ (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens) := by
  have hneq : genericPoint Y ≠ x := by
    intro heq
    subst x
    letI : Field (Y.presheaf.stalk (genericPoint Y)) :=
      inferInstanceAs (Field Y.functionField)
    have hzero : ringKrullDim (Y.presheaf.stalk (genericPoint Y)) = 0 :=
      ringKrullDim_eq_zero_of_field _
    rw [hzero] at hdim
    norm_num at hdim
  change genericPoint Y ∉ ({x} : Set Y)
  simpa [Set.mem_singleton_iff] using hneq

/-- The fully constructed tangent Euler comparison for a proper birational
resolution.  It includes the local Leray term and the point-supported
cokernel term, and derives all three surface-finiteness inputs from
properness.  In particular, it does not assume that the tangent comparison
is an isomorphism at the exceptional point. -/
theorem resolution_tangent_euler_of_proper_birational
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (rho : Z ⟶ Y) (x : Y)
    [IsProper p] [IsProper rho]
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (rho ≫ p)]
    [IsIntegral Y] [IsNormal Y] [IsIntegral Z]
    [Algebra K (Y.presheaf.stalk x)] [IsNoetherianRing (Y.presheaf.stalk x)]
    (bir : IsBirational rho) (hx : IsClosed ({x} : Set Y))
    (away : IsIso (rho ∣_ (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens)))
    (hdim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x))
    (proj : HasProjectiveEmbedding (Y.presheaf.stalk x) (stalkBaseChange rho x))
    (dim : topologicalKrullDim ((stalkBaseChangeStructure rho x).fiber
      (IsLocalRing.closedPoint (Y.presheaf.stalk x))) ≤ 1)
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k)) :
    ∃ f : (Scheme.Modules.pushforward rho).obj (tangentSheaf (rho ≫ p)) ⟶
        tangentSheaf p,
      (Scheme.Modules.restrictFunctor
        (Scheme.Opens.ι (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))).map f =
          (resolutionTangentRestrictionIso p rho
            (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens) away).hom ∧
      CategoryTheory.Mono f ∧ PointSectionSupport (cokernel f) x ∧
      FiniteDimensional K (surfaceH p 0 (cokernel f)) ∧
      FiniteDimensional K (fieldH (algebraMap K (Y.presheaf.stalk x))
        (stalkBaseChangeStructure rho x) 1
        (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
          (stalkBaseChangeStructure rho x)))) ∧
      surfaceEuler p (tangentSheaf p) =
        surfaceEuler (rho ≫ p) (tangentSheaf (rho ≫ p)) +
          Module.finrank K (fieldH (algebraMap K (Y.presheaf.stalk x))
            (stalkBaseChangeStructure rho x) 1
            (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
              (stalkBaseChangeStructure rho x)))) +
          Module.finrank K (surfaceH p 0 (cokernel f)) := by
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (rho ≫ p)
  let U : Y.Opens := ⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩
  have hgen : genericPoint Y ∈ U :=
    genericPoint_mem_complement_of_local_dim x hx hdim
  obtain ⟨f, hf, hmono, hs⟩ :=
    exists_resolution_tangent_comparison_mono_and_supportedAt_of_proper
      p rho bir x hx away hgen hdim
  letI : CategoryTheory.Mono f := hmono
  have haway : ∀ y, y ≠ x →
      topologicalKrullDim (rho.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞) :=
    dimension_away_of_restriction rho x U (fun _ hn => hn) away
  have hfinitePush : SurfaceFinite p
      ((Scheme.Modules.pushforward rho).obj (tangentSheaf (rho ≫ p))) :=
    resolution_tangent_pushforward_surfaceFinite p rho
  letI : (tangentSheaf (rho ≫ p)).IsCoherent :=
    relativeTangent_coherent (rho ≫ p)
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  have hfiniteZ : SurfaceFinite (rho ≫ p) (tangentSheaf (rho ≫ p)) :=
    surface_finite_of_proper (rho ≫ p) _
  have hfiniteY : SurfaceFinite p (tangentSheaf p) := surface_finite_of_proper p _
  obtain ⟨hQ, hL, hEuler⟩ := resolution_tangent_euler_with_point_defect
    p rho x hx proj dim haway coeff f hs hfinitePush hfiniteZ hfiniteY
  exact ⟨f, hf, hmono, hs, hQ, hL, hEuler⟩

end QHD.StacksBridge.Leray

end
