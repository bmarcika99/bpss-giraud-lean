import QHD.StacksBridge.ComplexBaseChange
import QHD.StacksBridge.ComplexProjectiveCharts
import QHD.StacksBridge.AnalyticAffineGerms
import QHD.StacksBridge.AnalyticStructureMap
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import Mathlib.Topology.Homeomorph.Lemmas

/-! # Reduced projective analytification over a subfield of ℂ

Use the analytic structure sheaf on the complex points of the scalar
extension. Its local models are polynomial zero loci with restrictions
of ambient holomorphic germs. Both maps to schemes are local on stalks.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Ample Stacks.ProjectiveFromSections Stacks.TwistPullbackPinned
open Stacks.AmpleProjectiveImmersion

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.Noether
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 380000

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))

abbrev complexSpace : TopCat.{0} := TopCat.of (Point p (Spec.algebraMap K ℂ))

abbrev complexScheme := pullback p (Spec.algebraMap K ℂ)

abbrev complexProjection : complexScheme p ⟶ complexSpec :=
  pullback.snd p (Spec.algebraMap K ℂ)

def complexHomeomorph : complexSpace p ≃ₜ Point (complexProjection p) (𝟙 complexSpec) :=
  baseChangeHomeomorph p (Spec.algebraMap K ℂ)

/-- The locally ringed space is defined intrinsically on the scalar extension. -/
abbrev analytification : LocallyRingedSpace.{0} :=
  analyticSpace (complexProjection p) (𝟙 complexSpec)

def toComplexScheme : analytification p ⟶ (complexScheme p).toLocallyRingedSpace :=
  structureMap (complexProjection p) (𝟙 complexSpec)

def toOriginal : analytification p ⟶ X.toLocallyRingedSpace :=
  toComplexScheme p ≫ (pullback.fst p (Spec.algebraMap K ℂ)).toLRSHom

theorem toOriginal_base (x : Point (complexProjection p) (𝟙 complexSpec)) :
    (toOriginal p).base x = center ((complexHomeomorph p).symm x) := rfl

theorem toOriginal_lift (x : complexSpace p) :
    (toOriginal p).base (complexHomeomorph p x) = center x :=
  center_lift p (Spec.algebraMap K ℂ) x

theorem constants_algebraMap (K : Type) [Field K] [Algebra K ℂ] (k : K) :
    constants (Spec.algebraMap K ℂ) ((Scheme.ΓSpecIso (.of K)).inv k) =
      algebraMap K ℂ k := by
  let f := CommRingCat.ofHom (algebraMap K ℂ)
  have e : (Spec.map f).appLE ⊤ ⊤ le_top = (Spec.map f).appTop :=
    (Spec.map f).appLE_eq_app
  have h : (Scheme.ΓSpecIso (.of K)).inv ≫ (Spec.map f).appLE ⊤ ⊤ le_top ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = f := by
    rw [e, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h k

theorem regular_constant (U : X.Opens) (k : K) :
    (regularToAnalytic p (Spec.algebraMap K ℂ) U
      (p.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of K)).inv k))).val =
        fun _ => algebraMap K ℂ k := by
  rw [structureMap_constants, constants_algebraMap]

theorem complex_projection_projective (hp : IsProjectiveMorphism p) :
    IsProjectiveMorphism (complexProjection p) := hp.baseChange (Spec.algebraMap K ℂ)

theorem complex_projection_smooth [Smooth p] : Smooth (complexProjection p) := by
  unfold complexProjection
  infer_instance

theorem complexSpace_topology (hp : IsProjectiveMorphism p) :
    CompactSpace (complexSpace p) ∧ T2Space (complexSpace p) ∧
      SecondCountableTopology (complexSpace p) := by
  obtain ⟨n, j, hj, hjp⟩ := hp
  letI : IsClosedImmersion j := hj
  have hs := embedding_generators p j hjp
  let s := pullbackCoordSection (integralProjection j)
  let b := Spec.algebraMap K ℂ
  exact ⟨compact_of_chartGenerators p b s hs, projective_separated p b ⟨n, j, hj⟩,
    countable_of_chartGenerators p b s hs⟩

theorem complexFibre_topology (hp : IsProjectiveMorphism p) :
    CompactSpace (Point (complexProjection p) (𝟙 complexSpec)) ∧
    T2Space (Point (complexProjection p) (𝟙 complexSpec)) ∧
    SecondCountableTopology (Point (complexProjection p) (𝟙 complexSpec)) := by
  obtain ⟨hc, ht, hs⟩ := complexSpace_topology p hp
  letI : CompactSpace (complexSpace p) := hc
  letI : T2Space (complexSpace p) := ht
  letI : SecondCountableTopology (complexSpace p) := hs
  exact ⟨(complexHomeomorph p).compactSpace, (complexHomeomorph p).t2Space,
    (complexHomeomorph p).symm.secondCountableTopology⟩

theorem analytification_topology (hp : IsProjectiveMorphism p) :
    CompactSpace (analytification p) ∧ T2Space (analytification p) ∧
      SecondCountableTopology (analytification p) :=
  complexFibre_topology p hp

omit [Algebra K ℂ] in
/-- At each point one finite set of coordinates works for all analytic
germs, on all analytic neighbourhoods of the point. -/
theorem projective_local_model (hp : IsProjectiveMorphism p)
    (b : complexSpec ⟶ Spec (.of K)) (x : Point p b) :
    ∃ (n : ℕ) (U : X.Opens) (hx : center x ∈ U) (a : Fin (n + 1) → Γ(X,U)),
      IsAffineOpen U ∧ Function.Surjective (presentation p a) ∧
      Topology.IsClosedEmbedding (coordinates p b a) ∧
      ∀ (D : Opens (Point p b)) (f : D → ℂ), HasExpression f x ↔
        ∃ G : (Fin (n + 1) → ℂ) → ℂ, ContDiffAt ℂ ∞ G (localCoordinates hx a x) ∧
          ∀ᶠ y in 𝓝 x, ∀ h : y ∈ D, f ⟨y, h⟩ = G (localCoordinates hx a y) := by
  obtain ⟨n, j, hj, hjp⟩ := hp
  letI : IsClosedImmersion j := hj
  have hs := embedding_generators p j hjp
  let s := pullbackCoordSection (integralProjection j)
  obtain ⟨i, hi⟩ := hs.1 (center x)
  have onto := presentation_surjective p (ratio s i) (hs.2.2 i)
  exact ⟨n, nvCover s i, hi, ratio s i, hs.2.1 i, onto,
    coordinates_closedEmbedding p b (ratio s i) (hs.2.1 i) onto,
    fun _ f => expression_in_chart_iff hi (ratio s i) (hs.2.1 i) onto f⟩

end QHD.StacksBridge.Analytification
