import StacksFrontier.AlgebraicGeometry.ReflexiveStalk.Restriction
import QHD.StacksBridge.GiraudTangentSections
import QHD.StacksBridge.ResolutionTangentPushforward
import QHD.ResolutionSingularity

/-! # The tangent pushforward at the marked stalk

Take degree zero in the local base change theorem. The module at the
marked point is the dual of the local Kähler module. Both sides of the
comparison therefore have depth at least two at that point.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open Stacks.AlgebraicGeometry.CoherenceCriteria
open Stacks.AlgebraicGeometry.ReflexiveModules
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 600000

variable {K A : Type u} [Field K] [CommRing A] {Y Z : Scheme.{u}}

/-- A normal Noetherian local domain of dimension at most one has
principal maximal ideal. The established embedding bound excludes it. -/
theorem local_dimension [IsDomain A] [IsLocalRing A] [IsNoetherianRing A]
    [IsIntegrallyClosed A] (sing : 3 ≤ (IsLocalRing.maximalIdeal A).spanFinrank) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim A := by
  by_contra! h
  have dim : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.mpr (by
    simpa using withBot_lt_two_le_one h)
  have low : Ring.DimensionLEOne A :=
    ⟨fun {p} hn hp => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp dim p hn hp⟩
  letI : IsDedekindDomain A :=
    (isDedekindDomain_iff A (FractionRing A)).mpr
      ⟨inferInstance,inferInstance,low,fun {_} => IsIntegrallyClosed.algebraMap_eq_of_integral⟩
  have ne : IsLocalRing.maximalIdeal A ≠ ⊥ := by
    intro eq
    rw [eq,Submodule.spanFinrank_bot] at sing
    omega
  have pr : (IsLocalRing.maximalIdeal A).IsPrincipal :=
    maximalIdeal_isPrincipal_of_isDedekindDomain A
  have one := (Submodule.spanFinrank_eq_one_iff (IsLocalRing.maximalIdeal A)).mpr ⟨pr,ne⟩
  omega

/-- An isomorphism of sheaves acts linearly over the full local ring. -/
def stalk_equiv {F G : Y.Modules} (e : F ≅ G) (x : Y) :
    F.presheaf.stalk x ≃ₗ[Y.presheaf.stalk x] G.presheaf.stalk x :=
  Stacks.AlgebraicGeometry.ReflexiveModules.stalkLinearEquivOfIso e x

/-- The order-zero edge, before specializing to tangent fields. -/
theorem pushforward_stalk (ρ : Z ⟶ Y) [IsProper ρ] (F : Z.Modules) [F.IsQuasicoherent]
    (x : Y) (G : (stalkBaseChange ρ x).Modules)
    (e : stalkBaseChangeModule ρ F x ≅ G) :
    Nonempty (((Scheme.Modules.pushforward ρ).obj F).presheaf.stalk x ≃ₗ[Y.presheaf.stalk x]
      sectionsOver (stalkBaseChangeStructure ρ x) G) := by
  let f := stalkBaseChangeStructure ρ x
  let z := ((Scheme.Modules.pushforward ρ).rightDerivedZeroIsoSelf.app F).symm
  obtain ⟨a⟩ := resolution_higherDirectImage_stalk ρ F x 0
  let b := ((ModuleCat.restrictScalars (baseRingHom (Y.presheaf.stalk x) f)).mapIso
    ((sectionsModuleFunctor (stalkBaseChange ρ x)).mapIso e)).toLinearEquiv
  exact ⟨(stalk_equiv z x) ≪≫ₗ (a ≪≫ₗ ((zeroSections f _) ≪≫ₗ b))⟩

theorem depth_derivations [IsLocalRing A] [IsNoetherianRing A]
    (K : Type u) [Field K] [Algebra K A] [Algebra.EssFiniteType K A]
    (h : (2 : ℕ∞) ≤ Module.depth A (IsLocalRing.maximalIdeal A) A) :
    (2 : ℕ∞) ≤ Module.depth A (IsLocalRing.maximalIdeal A) (Derivation K A A) := by
  letI : Module.Finite A (KaehlerDifferential K A) := KaehlerDifferential.finite K A
  let e : (KaehlerDifferential K A →ₗ[A] A) ≃ₗ[A] Derivation K A A :=
    KaehlerDifferential.linearMapEquivDerivation K A
  rw [Module.depth_eq_depth_of_linearEquiv (IsLocalRing.maximalIdeal A) e.symm]
  exact (one_le_depth_and_two_le_depth_linearMap
    (R := A) (M := KaehlerDifferential K A) (N := A)).2 h

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    [CharZero K] [IsIntegral Y] [IsNormal Y]
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y) [IsProper ρ]
    [LocallyOfFinitePresentation (ρ ≫ p)]

/-- The tangent pushforward stalk, over the marked local ring itself. -/
theorem tangent_stalk (x : Y)
    [algK : Algebra K (Y.presheaf.stalk x)]
    [essK : Algebra.EssFiniteType K (Y.presheaf.stalk x)]
    {C : ι → EmbeddedLine (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x)}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism (stalkBaseChangeStructure ρ x))
    (iso : IsIso (stalkBaseChangeStructure ρ x ∣_ puncturedSpectrum (Y.presheaf.stalk x)))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k)) :
    Nonempty (((Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))).presheaf.stalk x
      ≃ₗ[Y.presheaf.stalk x] Derivation K (Y.presheaf.stalk x) (Y.presheaf.stalk x)) := by
  -- Reuse the exact algebra instance supplied by the caller in both lifting APIs.
  letI : Algebra K (Y.presheaf.stalk x) := algK
  letI : Algebra.EssFiniteType K (Y.presheaf.stalk x) := essK
  let f : stalkBaseChange ρ x ⟶ Spec (.of (Y.presheaf.stalk x)) :=
    stalkBaseChangeStructure ρ x
  let F := tangentSheaf (ρ ≫ p)
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ p)
  letI : F.IsCoherent := relativeTangent_coherent (ρ ≫ p)
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : IsNoetherianRing (Y.presheaf.stalk x) :=
    Algebra.EssFiniteType.isNoetherianRing K (Y.presheaf.stalk x)
  letI : IsIntegrallyClosed (Y.presheaf.stalk x) := IsNormal.stalk_normal x
  letI : IsProper f := isProper_of_isProjectiveMorphism _ proj
  letI : IsIntegral (stalkBaseChange ρ x) :=
    resolution_integral_cartier b a (H.family proj iso) H.configuration
  letI : IsLocallyNoetherian (stalkBaseChange ρ x) := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule (stalkBaseChange ρ x)).IsCoherent := structureSheaf_isCoherent _
  obtain ⟨s⟩ := pushforward_stalk ρ F x
    (tangent (A := Y.presheaf.stalk x) K f) (Leray.stalk_tangent p ρ x coeff)
  have hLifts : Lifts (K := K) (A := Y.presheaf.stalk x)
      (baseAlg := algK) f :=
    abc_lifts (K := K) (A := Y.presheaf.stalk x) (baseAlg := algK)
      (X := stalkBaseChange ρ x) (f := f) (C := C)
      b a proj iso H nodes rat
  obtain ⟨e⟩ := sections_equiv (K := K) (A := Y.presheaf.stalk x) (f := f)
    (baseAlg := algK) hLifts
  exact ⟨s ≪≫ₗ e⟩

end QHD.StacksBridge.TangentLift
