import QHD.StacksBridge.RelativeTangentDefectAffine
import StacksFrontier.Topology.Sheaves.Cohomology.CechAcyclicity.FlasqueModulesAreAcyclic

/-! # Support and Euler jump of the canonical tangent defect

A module supported at one closed point is flasque. Smooth affine
neighbourhoods away from that point give the required support condition
for the actual cokernel of the relative tangent comparison. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Stacks.Divisors QHD.StacksBridge.OpenCech
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 500000

variable {X X' S S' : Scheme.{u}}

/-- Sectionwise support at a point; this does not assert any cohomology
vanishing or finiteness. -/
def PointSectionSupport (F : X.Modules) (x : X) : Prop :=
  ∀ U : X.Opens, x ∉ U → Subsingleton Γ(F,U)

private theorem pointCover (x : X) (hx : IsClosed ({x} : Set X))
    {U V : X.Opens} (h : U ≤ V) (hxU : x ∈ U) :
    U ⊔ (V ⊓ (⟨({x} : Set X)ᶜ,hx.isOpen_compl⟩ : X.Opens)) = V := by
  ext y
  change (y ∈ U ∨ (y ∈ V ∧ y ∈ ({x} : Set X)ᶜ)) ↔ y ∈ V
  constructor
  · rintro (hy | ⟨hy,_⟩)
    · exact h hy
    · exact hy
  · intro hy
    by_cases he : y = x
    · exact Or.inl (he.symm ▸ hxU)
    · exact Or.inr ⟨hy,by simpa using he⟩

/-- Extension by zero on the complement of the closed support point. -/
theorem pointSupported_restriction_surjective (F : X.Modules) (x : X)
    (hx : IsClosed ({x} : Set X)) (hs : PointSectionSupport F x)
    {U V : X.Opens} (h : U ≤ V) : Function.Surjective (res F h) := by
  classical
  intro a
  by_cases hxU : x ∈ U
  · let W : X.Opens := ⟨({x} : Set X)ᶜ,hx.isOpen_compl⟩
    have hxW : x ∉ W := by simp [W]
    have hc : U ⊔ (V ⊓ W) = V := pointCover x hx h hxU
    have hz : Subsingleton Γ(F,U ⊓ (V ⊓ W)) :=
      hs _ (fun h => hxW h.2.2)
    obtain ⟨z,hz',_⟩ := OpenCech.glue F hc a 0 (hz.elim _ _)
    exact ⟨z,hz'⟩
  · exact ⟨0,(hs U hxU).elim _ _⟩

/-- A section of a point-supported sheaf is determined by its
restriction to any neighbourhood of the support point. -/
theorem pointSupported_restriction_injective (F : X.Modules) (x : X)
    (hx : IsClosed ({x} : Set X)) (hs : PointSectionSupport F x)
    {U V : X.Opens} (h : U ≤ V) (hxU : x ∈ U) : Function.Injective (res F h) := by
  intro a b hab
  let W : X.Opens := ⟨({x} : Set X)ᶜ,hx.isOpen_compl⟩
  have hxW : x ∉ W := by simp [W]
  have hc : U ⊔ (V ⊓ W) = V := pointCover x hx h hxU
  exact OpenCech.unique F hc a b hab ((hs (V ⊓ W) (fun h => hxW h.2)).elim _ _)

theorem pointSupported_isFlasque (F : X.Modules) (x : X)
    (hx : IsClosed ({x} : Set X)) (hs : PointSectionSupport F x) :
    TopCat.Presheaf.IsFlasque (X := TopCat.of X)
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj := by
  exact ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).mpr
    (pointSupported_restriction_surjective F x hx hs (leOfHom i.unop))⟩

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Tag 09SY: a flasque module sheaf has no higher cohomology. -/
theorem pointSupported_higher {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (F : X.Modules) (x : X) (hx : IsClosed ({x} : Set X))
    (hs : PointSectionSupport F x) (n : ℕ) (hn : 0 < n) :
    Subsingleton (surfaceH p n F) := by
  let L := OpenCech.ev X (⊤ : X.Opens)
  have ha : L.rightAcyclic F :=
    Stacks.Cohomology.FlasqueAcyclic.rightAcyclic_evaluation_of_isFlasque
      X.ringCatSheaf F ⊤ (pointSupported_isFlasque F x hx hs)
  have hz : IsZero ((L.rightDerived n).obj F) :=
    (rightAcyclic_iff_isZero_rightDerived L F).mp ha n hn
  -- surfaceH uses the two scalar restrictions, rather than the
  -- evaluation cohomology object over Gamma(X, top) itself.
  letI : (ModuleCat.restrictScalars
      (Stacks.Cohomology.FormalFunctions.baseRingHom K p)).Additive := ⟨by intros; rfl⟩
  letI : (ModuleCat.restrictScalars (RingHom.id K)).Additive := ⟨by intros; rfl⟩
  have hA : IsZero (Stacks.Cohomology.FormalFunctions.cohomologyOverBase K p n F) :=
    Functor.map_isZero (ModuleCat.restrictScalars
      (Stacks.Cohomology.FormalFunctions.baseRingHom K p)) hz
  have hK : IsZero (surfaceH p n F) :=
    Functor.map_isZero (ModuleCat.restrictScalars (RingHom.id K)) hA
  exact ModuleCat.subsingleton_of_isZero hK

/-- The actual global degree-zero defect is recovered on any open
neighbourhood of the closed support point, with the field action. -/
def pointSupported_sections {K : Type u} [Field K] (p : X ⟶ Spec (.of K))
    (F : X.Modules) (x : X) (hx : IsClosed ({x} : Set X))
    (hs : PointSectionSupport F x) (U : X.Opens) (hxU : x ∈ U) :
    surfaceH p 0 F ≃ₗ[K] OpenCech.fieldSections (RingHom.id K) p F U := by
  refine LinearEquiv.ofBijective (OpenCech.atOpen (RingHom.id K) p F U) ⟨?_,?_⟩
  · exact (pointSupported_restriction_injective F x hx hs le_top hxU).comp
      (OpenCech.atZero (RingHom.id K) p F).injective
  · exact (pointSupported_restriction_surjective F x hx hs le_top).comp
      (OpenCech.atZero (RingHom.id K) p F).surjective

/-- Away from x, assume the ordinary geometric local projectivity
condition on the relative cotangent module. No assertion about the
cokernel or its cohomology is included in this hypothesis. -/
def ProjectiveCotangentNeighbourhoods (i : X' ⟶ X) (p : X ⟶ S) (x : X') : Prop :=
  ∀ (W : X'.Opens) (y : X'), y ∈ W → y ≠ x →
    ∃ U : X.Opens, IsAffineOpen U ∧ y ∈ i ⁻¹ᵁ U ∧ i ⁻¹ᵁ U ≤ W ∧
      Module.Projective Γ(X,U) Γ(p.relativeDifferentials,U)

/-- Smooth affine coordinate algebras suffice for the geometric local
projectivity condition. -/
theorem projectiveCotangentNeighbourhoods_of_smoothCharts (i : X' ⟶ X) (p : X ⟶ S)
    (x : X') (charts : ∀ (W : X'.Opens) (y : X'), y ∈ W → y ≠ x →
      ∃ (U : X.Opens) (V : S.Opens) (hUV : U ≤ p ⁻¹ᵁ V),
        IsAffineOpen U ∧ IsAffineOpen V ∧ y ∈ i ⁻¹ᵁ U ∧ i ⁻¹ᵁ U ≤ W ∧
          (letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
           Algebra.FormallySmooth Γ(S,V) Γ(X,U))) :
    ProjectiveCotangentNeighbourhoods i p x := by
  intro W y hy hn
  obtain ⟨U,V,hUV,hU,hV,hyU,hUW,hs⟩ := charts W y hy hn
  exact ⟨U,hU,hyU,hUW,relativeCotangent_projective_of_formallySmooth p hU hV hUV hs⟩

/-- Derive point support of the actual cokernel, by local surjectivity
on the complement. The sheaf condition handles arbitrary opens. -/
theorem relativeTangentDefect_supportedAt (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    [CategoryTheory.Mono (relativeTangentBaseChangeMap i p' p g h)]
    (x : X') (charts : ProjectiveCotangentNeighbourhoods i p x) :
    PointSectionSupport (cokernel (relativeTangentBaseChangeMap i p' p g h)) x := by
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  letI : (relativeTangentSheaf p).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : ((Scheme.Modules.pullback i).obj (relativeTangentSheaf p)).IsQuasicoherent := inferInstance
  let c := relativeTangentBaseChangeMap i p' p g h
  intro W hx
  refine ⟨fun a b => ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext (cokernel c).isSheaf
  intro y hy
  obtain ⟨U,hU,hyU,hUW,hproj⟩ := charts W y hy (fun he => hx (he ▸ hy))
  refine ⟨i ⁻¹ᵁ U,hUW,hyU,?_⟩
  exact (affine_cokernel_subsingleton c (hU.preimage i)
    (relativeTangentBaseChange_surjective_of_projective i p' p g h hU hproj)).elim _ _

namespace SurfaceFamily

variable {K J : Type u} [Field K] [Field J]
  {Y : SurfaceData K} {W : SurfaceData J} (D : SurfaceFamily Y W)

theorem specialTangentDefect_supportedAt [IsLocallyNoetherian D.base]
    [IsClosedImmersion D.specialPoint] (hc : IsEffectiveCartierDivisor D.special.ker)
    (x : Y.scheme) (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x) :
    PointSectionSupport D.specialTangentDefect x := by
  letI := D.presented
  letI : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.morphism
  letI : IsClosedImmersion D.special :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) D.specialSquare.flip inferInstance
  letI : CategoryTheory.Mono
      (relativeTangentBaseChangeMap D.special Y.base D.morphism D.specialPoint D.specialSquare) := by
    change CategoryTheory.Mono D.relativeTangent_specialMap
    exact D.relativeTangent_specialMap_mono hc
  exact relativeTangentDefect_supportedAt D.special Y.base D.morphism
    D.specialPoint D.specialSquare x charts

/-- The old cohomological point-quotient record can now be constructed
with the actual canonical tangent map and its actual cokernel. -/
def specialTangentDefect_pointQuotient [IsLocallyNoetherian D.base]
    [IsClosedImmersion D.specialPoint] (hc : IsEffectiveCartierDivisor D.special.ker)
    (x : Y.scheme) (hx : IsClosed ({x} : Set Y.scheme))
    (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x) :
    PointQuotient Y.base ((Scheme.Modules.pullback D.special).obj D.relativeTangent)
      (tangentSheaf Y.base) D.specialTangentDefect where
  seq := ⟨D.relativeTangent_specialMap,cokernel.π _,cokernel.condition _,
    D.specialTangentDefect_shortExact hc⟩
  one := pointSupported_higher Y.base _ x hx (D.specialTangentDefect_supportedAt hc x charts) 1 (by decide)
  two := pointSupported_higher Y.base _ x hx (D.specialTangentDefect_supportedAt hc x charts) 2 (by decide)

/-- Euler jump directly from the actual relative tangent sheaf. There
is no supplied special-fibre identification or supplied vanishing of the
defect cohomology. Identification of the local singularity rings with
the affine chart and its localization is a separate step. -/
theorem specialTangentDefect_jump [IsLocallyNoetherian D.base] [IsAffine D.base]
    [IsDedekindDomain Γ(D.base,⊤)] [Flat D.genericPoint]
    [IsClosedImmersion D.specialPoint] (hc : IsEffectiveCartierDivisor D.special.ker)
    (x : Y.scheme) (hx : IsClosed ({x} : Set Y.scheme))
    (charts : ProjectiveCotangentNeighbourhoods D.special D.morphism x)
    (eη : tangentSheaf W.base ≅ W.tangent) :
    FiniteDimensional K (surfaceH Y.base 0 D.specialTangentDefect) ∧
    surfaceEuler Y.base (tangentSheaf Y.base) =
      W.chiT + Module.finrank K (surfaceH Y.base 0 D.specialTangentDefect) := by
  letI := D.presented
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
  letI : CategoryTheory.Mono D.relativeTangent_specialMap := D.relativeTangent_specialMap_mono hc
  letI : F.IsCoherent := Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono
    D.relativeTangent_specialMap
  obtain ⟨hf,he⟩ := (D.specialTangentDefect_pointQuotient hc x hx charts).euler
    (surface_finite_of_proper Y.base F) (surface_finite_of_proper Y.base (tangentSheaf Y.base))
  rw [D.relativeTangent_equal_euler (Iso.refl F) eη] at he
  exact ⟨hf,he⟩

end SurfaceFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.pointSupported_restriction_surjective
#print axioms QHD.StacksBridge.pointSupported_restriction_injective
#print axioms QHD.StacksBridge.pointSupported_isFlasque
#print axioms QHD.StacksBridge.pointSupported_higher
#print axioms QHD.StacksBridge.pointSupported_sections
#print axioms QHD.StacksBridge.projectiveCotangentNeighbourhoods_of_smoothCharts
#print axioms QHD.StacksBridge.relativeTangentDefect_supportedAt
#print axioms QHD.StacksBridge.SurfaceFamily.specialTangentDefect_jump
