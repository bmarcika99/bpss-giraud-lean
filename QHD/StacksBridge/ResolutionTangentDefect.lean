import QHD.StacksBridge.ResolutionTangentComparison
import QHD.StacksBridge.RelativeTangentDefectSupport
import QHD.StacksBridge.SurfaceEuler
import StacksFrontier.AlgebraicGeometry.Divisors.Reflexive.HullExtensionUniqueness
import StacksFrontier.AlgebraicGeometry.ResolutionsAndBounds.SubsheafRange
import StacksFrontier.AlgebraicGeometry.Scheme.AffineOpenNeighborhood

/-! # The point-supported tangent defect of a resolution

The comparison map from the pushforward tangent sheaf to the target tangent
sheaf is an isomorphism away from the exceptional point.  This file isolates
the exact additional inputs needed to turn that comparison into a point-
supported cokernel and then into an Euler-characteristic correction.

No isomorphism at the exceptional point is asserted.  Instead, the result
keeps the possible finite-length cokernel as an explicit correction term.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.ReflexiveModules
open QHD.StacksBridge
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.Leray

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5200000
set_option synthInstance.maxHeartbeats 600000

/-- The stalk map at the generic point is an isomorphism whenever the
restriction of a morphism to an open containing that point is an isomorphism.
This is the naturality square of `restrictStalkNatIso`. -/
private theorem isIso_generic_stalkMap_of_isIso_restrict
    {X : Scheme.{u}} [IsIntegral X] (U : X.Opens)
    {F G : X.Modules} (f : F ⟶ G)
    (hη : genericPoint X ∈ U)
    (hf : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) :
    IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map
      ((Scheme.Modules.toPresheaf X).map f)) := by
  let w : U.toScheme := ⟨genericPoint X, hη⟩
  letI : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := hf
  have hres : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} w).map
      ((Scheme.Modules.toPresheaf U.toScheme).map
        ((Scheme.Modules.restrictFunctor U.ι).map f))) := inferInstance
  have hcomp : IsIso (((TopCat.Presheaf.stalkFunctor Ab.{u} w).map
      ((Scheme.Modules.toPresheaf U.toScheme).map
        ((Scheme.Modules.restrictFunctor U.ι).map f))) ≫
      (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app G) := inferInstance
  have hnat :
      (TopCat.Presheaf.stalkFunctor Ab.{u} w).map
          ((Scheme.Modules.toPresheaf U.toScheme).map
            ((Scheme.Modules.restrictFunctor U.ι).map f)) ≫
        (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app G =
      (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app F ≫
        (TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι.base w)).map
          ((Scheme.Modules.toPresheaf X).map f) := by
    simpa only [Functor.comp_map] using
      (Scheme.Modules.restrictStalkNatIso U.ι w).hom.naturality f
  letI : IsIso ((Scheme.Modules.restrictStalkNatIso U.ι w).hom.app F ≫
      (TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι.base w)).map
        ((Scheme.Modules.toPresheaf X).map f)) := by
    rw [← hnat]
    exact hcomp
  have hmap : IsIso ((TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι.base w)).map
      ((Scheme.Modules.toPresheaf X).map f)) :=
    IsIso.of_isIso_comp_left
      ((Scheme.Modules.restrictStalkNatIso U.ι w).hom.app F) _
  simpa [w] using hmap

/-- The extension of a morphism into a reflexive target is unique if its
restriction is prescribed on an open containing the generic point.  In
particular, the comparison morphism constructed by the depth-two extension
lemma is canonical. -/
theorem resolution_tangent_comparison_unique
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (U : Y.Opens) (hη : genericPoint Y ∈ U)
    (away : IsIso (ρ ∣_ U))
    (f g : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p)
    (hf : (Scheme.Modules.restrictFunctor U.ι).map f =
      (resolutionTangentRestrictionIso p ρ U away).hom)
    (hg : (Scheme.Modules.restrictFunctor U.ι).map g =
      (resolutionTangentRestrictionIso p ρ U away).hom) :
    f = g := by
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (tangentSheaf p).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have htan : IsReflexive (tangentSheaf p) := tangent_isReflexive p
  have htf : IsTorsionFree (tangentSheaf p) :=
    Stacks.AlgebraicGeometry.ReflexiveModules.isTorsionFree_of_isReflexive _ htan
  let w : U.toScheme := ⟨genericPoint Y, hη⟩
  have hrestr : (Scheme.Modules.restrictFunctor U.ι).map f =
      (Scheme.Modules.restrictFunctor U.ι).map g := hf.trans hg.symm
  have hleft := congrArg (fun q =>
    (TopCat.Presheaf.stalkFunctor Ab.{u} w).map
      ((Scheme.Modules.toPresheaf U.toScheme).map q)) hrestr
  have hmaps :
      (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app
          ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) ≫
        (TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint Y)).map
          (Scheme.Modules.Hom.mapPresheaf f) =
      (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app
          ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) ≫
        (TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint Y)).map
          (Scheme.Modules.Hom.mapPresheaf g) := by
    have hnatf := (Scheme.Modules.restrictStalkNatIso U.ι w).hom.naturality f
    have hnatg := (Scheme.Modules.restrictStalkNatIso U.ι w).hom.naturality g
    calc
      _ = (TopCat.Presheaf.stalkFunctor Ab.{u} w).map
            ((Scheme.Modules.toPresheaf U.toScheme).map
              ((Scheme.Modules.restrictFunctor U.ι).map f)) ≫
            (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app (tangentSheaf p) := hnatf.symm
      _ = (TopCat.Presheaf.stalkFunctor Ab.{u} w).map
            ((Scheme.Modules.toPresheaf U.toScheme).map
              ((Scheme.Modules.restrictFunctor U.ι).map g)) ≫
            (Scheme.Modules.restrictStalkNatIso U.ι w).hom.app (tangentSheaf p) := by rw [hleft]
      _ = _ := hnatg
  have hstalk :
      (TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint Y)).map
          (Scheme.Modules.Hom.mapPresheaf f) =
        (TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint Y)).map
          (Scheme.Modules.Hom.mapPresheaf g) :=
    (cancel_epi ((Scheme.Modules.restrictStalkNatIso U.ι w).hom.app
      ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))))).mp hmaps
  exact _root_.AlgebraicGeometry.hom_ext_of_generic_stalkFunctor_map_eq
    htf f g (fun m => congrArg (fun q => q m) hstalk)

/-- A morphism from a torsion-free quasi-coherent module which is an
isomorphism on an open containing the generic point is a monomorphism.
The kernel would be a torsion subsheaf, hence vanishes. -/
theorem mono_of_isIso_restrict_of_isTorsionFree
    {X : Scheme.{u}} [IsIntegral X] {F G : X.Modules} [F.IsQuasicoherent]
    (hF : IsTorsionFree F) (U : X.Opens) (hη : genericPoint X ∈ U)
    (f : F ⟶ G) (hf : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f)) : CategoryTheory.Mono f := by
  apply Stacks.AlgebraicGeometry.Subsheaf.mono_of_injective_app f
  intro V a b hab
  by_cases hηV : genericPoint X ∈ V
  · have hstalk := isIso_generic_stalkMap_of_isIso_restrict U f hη hf
    have hinj : Function.Injective
        ((TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map
          (Scheme.Modules.Hom.mapPresheaf f)) := by
      rw [ConcreteCategory.isIso_iff_bijective] at hstalk
      exact hstalk.1
    have hkey : G.presheaf.germ V (genericPoint X) hηV (f.app V (a - b)) =
        ((TopCat.Presheaf.stalkFunctor Ab.{u} (genericPoint X)).map
          (Scheme.Modules.Hom.mapPresheaf f))
          (F.presheaf.germ V (genericPoint X) hηV (a - b)) := by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, Scheme.Modules.mapPresheaf_app]
    have hsection : f.app V (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hgerm : F.presheaf.germ V (genericPoint X) hηV (a - b) = 0 := by
      apply hinj
      calc
        _ = G.presheaf.germ V (genericPoint X) hηV (f.app V (a - b)) := hkey.symm
        _ = 0 := by rw [hsection]; simp
        _ = _ := (map_zero _).symm
    have hinjGerm := AlgebraicGeometry.injective_generic_germ_of_isTorsionFree F hF hηV
    have hzero : F.presheaf.germ V (genericPoint X) hηV (a - b) =
        F.presheaf.germ V (genericPoint X) hηV 0 := by simpa using hgerm
    exact sub_eq_zero.mp (hinjGerm hzero)
  · exact (AlgebraicGeometry.subsingleton_sections_of_notMem_genericPoint F V hηV).elim _ _

/-- If a monomorphism is surjective on sections over every affine open
avoiding `x`, its cokernel is sectionwise supported at `x`. -/
theorem cokernel_pointSupported_of_affine_surjective
    {X : Scheme.{u}} {F G : X.Modules} (f : F ⟶ G) [CategoryTheory.Mono f] [F.IsQuasicoherent]
    (x : X)
    (hsurj : ∀ U : X.affineOpens, x ∉ (U : X.Opens) →
      Function.Surjective (f.app U.val)) :
    PointSectionSupport (cokernel f) x := by
  intro W hxW
  refine ⟨fun a b => ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext (cokernel f).isSheaf
  intro y hy
  obtain ⟨U, hyU, hUW⟩ := AlgebraicGeometry.exists_affineOpen_mem_le y W hy
  refine ⟨U.val, hUW, hyU, ?_⟩
  exact (affine_cokernel_subsingleton f U.property (hsurj U (fun h => hxW (hUW h)))).elim _ _

/-- Surjectivity on sections over an open contained in the isomorphism
locus follows by evaluating the restricted isomorphism on that open. -/
theorem affine_sections_surjective_of_restrict_isIso
    {X : Scheme.{u}} {F G : X.Modules} (U : X.Opens)
    (f : F ⟶ G) (hf : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f))
    (W : X.affineOpens) (hWU : W.val ≤ U) :
    Function.Surjective (f.app W.val) := by
  let V : U.toScheme.Opens := U.ι ⁻¹ᵁ W.val
  have himage : U.ι ''ᵁ V = W.val := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hy
      exact ⟨⟨y, hWU hy⟩, hy, rfl⟩
  letI : IsIso ((Scheme.Modules.restrictFunctor U.ι).map f) := hf
  have hcomponent : IsIso (((Scheme.Modules.restrictFunctor U.ι).map f).app V) := inferInstance
  rw [ConcreteCategory.isIso_iff_bijective] at hcomponent
  have hsurjImage : Function.Surjective (f.app (U.ι ''ᵁ V)) := by
    change Function.Surjective (((Scheme.Modules.restrictFunctor U.ι).map f).app V)
    exact hcomponent.2
  rw [← himage]
  exact hsurjImage

/-- If a morphism is an isomorphism on the complement of a closed point,
its cokernel is sectionwise supported at that point, provided the map is
already known to be a monomorphism. -/
theorem cokernel_pointSupported_of_isIso_restrict_complement
    {X : Scheme.{u}} (x : X) (hx : IsClosed ({x} : Set X))
    {F G : X.Modules} (f : F ⟶ G) [CategoryTheory.Mono f] [F.IsQuasicoherent]
    (hf : IsIso ((Scheme.Modules.restrictFunctor
      (Scheme.Opens.ι (⟨({x} : Set X)ᶜ, hx.isOpen_compl⟩ : X.Opens))).map f)) :
    PointSectionSupport (cokernel f) x := by
  apply cokernel_pointSupported_of_affine_surjective f x
  intro W hxW
  have hWU : W.val ≤ (⟨({x} : Set X)ᶜ, hx.isOpen_compl⟩ : X.Opens) := by
    intro y hy
    change y ∉ ({x} : Set X)
    intro hxy
    exact hxW ((Set.mem_singleton_iff.mp hxy).symm ▸ hy)
  exact affine_sections_surjective_of_restrict_isIso _ f hf W hWU

/-- For the resolution tangent comparison, the restriction isomorphism and
torsion-freeness of the pushforward source imply both monomorphy and point
support of the cokernel.  The torsion-freeness input is kept explicit: it is
the remaining geometric property of the direct image to establish. -/
theorem resolution_tangent_comparison_mono_and_supportedAt
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation p]
    [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsIntegral Y] [IsLocallyNoetherian Y]
    (x : Y) (hx : IsClosed ({x} : Set Y))
    (U : Y.Opens)
    (hU : U = (⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩ : Y.Opens))
    (away : IsIso (ρ ∣_ U))
    (hη : genericPoint Y ∈ U)
    (f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p)
    (hf : (Scheme.Modules.restrictFunctor U.ι).map f =
      (resolutionTangentRestrictionIso p ρ U away).hom)
    [((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))).IsQuasicoherent]
    (hF : IsTorsionFree ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)))) :
    CategoryTheory.Mono f ∧ PointSectionSupport (cokernel f) x := by
  subst U
  let U0 : Y.Opens := ⟨({x} : Set Y)ᶜ, hx.isOpen_compl⟩
  have hfi : IsIso ((Scheme.Modules.restrictFunctor (Scheme.Opens.ι U0)).map f) := by
    rw [hf]
    infer_instance
  have hmono := mono_of_isIso_restrict_of_isTorsionFree
    (F := (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)))
    (G := tangentSheaf p) hF U0 hη f hfi
  letI : CategoryTheory.Mono f := hmono
  exact ⟨hmono, cokernel_pointSupported_of_isIso_restrict_complement x hx f (by
    simpa [U0] using hfi)⟩

/-- The actual tangent comparison, once it is a monomorphism and its
cokernel is supported at the exceptional point, gives a `PointQuotient`
for the Euler-characteristic sequence. -/
def resolutionTangentPointQuotient
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) (x : Y)
    (hx : IsClosed ({x} : Set Y))
    (f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p) [CategoryTheory.Mono f]
    (hs : PointSectionSupport (cokernel f) x) :
    PointQuotient p ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)))
      (tangentSheaf p) (cokernel f) where
  seq := ⟨f, cokernel.π f, cokernel.condition f,
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f)
      (inferInstanceAs (CategoryTheory.Mono f))
      (inferInstanceAs (CategoryTheory.Epi (cokernel.π f)))⟩
  one := pointSupported_higher p (cokernel f) x hx hs 1 (by decide)
  two := pointSupported_higher p (cokernel f) x hx hs 2 (by decide)

/-- The Euler correction from the tangent comparison is the dimension of
its point-supported cokernel. -/
theorem resolutionTangentPointQuotient_euler
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) (x : Y)
    (hx : IsClosed ({x} : Set Y))
    (f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p) [CategoryTheory.Mono f]
    (hs : PointSectionSupport (cokernel f) x)
    (hF : SurfaceFinite p ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))))
    (hG : SurfaceFinite p (tangentSheaf p)) :
    FiniteDimensional K (surfaceH p 0 (cokernel f)) ∧
      surfaceEuler p (tangentSheaf p) =
        surfaceEuler p ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))) +
          Module.finrank K (surfaceH p 0 (cokernel f)) :=
  (resolutionTangentPointQuotient p ρ x hx f hs).euler hF hG

/-- Combining the point-supported tangent defect with the Leray edge gives
the full Euler correction.  The two local terms are distinct: the Leray
term from the first higher direct image, and the cokernel measuring vector
fields which do not lift through the resolution. -/
theorem resolution_tangent_euler_with_point_defect
    {K : Type u} [Field K] {Y Z : Scheme.{u}}
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) (x : Y)
    [Algebra K (Y.presheaf.stalk x)] [IsProper ρ]
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (ρ ≫ p)]
    [IsLocallyNoetherian Z]
    (hx : IsClosed ({x} : Set Y))
    [IsNoetherianRing (Y.presheaf.stalk x)]
    (proj : HasProjectiveEmbedding (Y.presheaf.stalk x) (stalkBaseChange ρ x))
    (dim : topologicalKrullDim ((stalkBaseChangeStructure ρ x).fiber
      (IsLocalRing.closedPoint (Y.presheaf.stalk x))) ≤ 1)
    (away : ∀ y, y ≠ x → topologicalKrullDim (ρ.fiber y) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k))
    (f : (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ⟶
      tangentSheaf p) [CategoryTheory.Mono f]
    (hs : PointSectionSupport (cokernel f) x)
    (finitePush : SurfaceFinite p
      ((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))))
    (finiteZ : SurfaceFinite (ρ ≫ p) (tangentSheaf (ρ ≫ p)))
    (finiteY : SurfaceFinite p (tangentSheaf p)) :
    FiniteDimensional K (surfaceH p 0 (cokernel f)) ∧
      FiniteDimensional K (fieldH (algebraMap K (Y.presheaf.stalk x))
        (stalkBaseChangeStructure ρ x) 1
        (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
          (stalkBaseChangeStructure ρ x)))) ∧
      surfaceEuler p (tangentSheaf p) =
        surfaceEuler (ρ ≫ p) (tangentSheaf (ρ ≫ p)) +
          Module.finrank K (fieldH (algebraMap K (Y.presheaf.stalk x))
            (stalkBaseChangeStructure ρ x) 1
            (tangentSheaf (resolutionOver (algebraMap K (Y.presheaf.stalk x))
              (stalkBaseChangeStructure ρ x)))) +
          Module.finrank K (surfaceH p 0 (cokernel f)) := by
  let D := resolutionTangentPointQuotient p ρ x hx f hs
  have hQ := D.euler finitePush finiteY
  obtain ⟨E⟩ := tangent_pushforward_edge ρ x p hx proj dim away coeff
  have hL := E.euler finitePush finiteZ
  refine ⟨hQ.1, hL.1, ?_⟩
  rw [hQ.2, hL.2]

end QHD.StacksBridge.Leray
