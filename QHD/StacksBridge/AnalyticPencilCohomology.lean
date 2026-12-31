import QHD.StacksBridge.AnalyticPencilLinear
import QHD.StacksBridge.AnalyticPowerVanishing
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive

/-! # Cohomology of a pencil and its successive quotients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

open scoped Stacks.StandardDerivedModel

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {V : TopCat.{0}} [ChartedSpace CPlane V]

abbrev analyticH (q : ℕ) : _root_.Modules (holoSpace V) ⥤ ModuleCat.{0} ℂ :=
  ((ComparisonPair.sections (holoSpace V)).rightDerived q) ⋙
    ModuleCat.restrictScalars (holoScalars V)

abbrev twistH (q : ℕ) (P : ℕ → _root_.Modules (holoSpace V)) (n : ℕ) : ModuleCat.{0} ℂ :=
  (analyticH (V := V) q).obj (P n)

abbrev twistMap {P : ℕ → _root_.Modules (holoSpace V)} (q : ℕ)
    (a : ∀ n : ℕ, P n ⟶ P (n+1)) (n : ℕ) : twistH q P n →ₗ[ℂ] twistH q P (n+1) :=
  ((analyticH (V := V) q).map (a n)).hom

section Exact

variable {F G T : _root_.Modules (holoSpace V)}
  {i : F ⟶ G} {p : G ⟶ T} {w : i ≫ p = 0}

theorem finite_middle_cohomology (hs : (ShortComplex.mk i p w).ShortExact) (q : ℕ)
    (hf : FiniteDimensional ℂ ((analyticH (V := V) q).obj F))
    (ht : FiniteDimensional ℂ ((analyticH (V := V) q).obj T)) :
    FiniteDimensional ℂ ((analyticH (V := V) q).obj G) := by
  let L := ComparisonPair.sections (holoSpace V)
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  let H := analyticH (V := V) q
  exact finite_middle (H.map i).hom (H.map p).hom
    (fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_map hs q)) x) hf ht

theorem finite_quotient_cohomology (hs : (ShortComplex.mk i p w).ShortExact) (q : ℕ)
    (hg : FiniteDimensional ℂ ((analyticH (V := V) q).obj G))
    (hf : FiniteDimensional ℂ ((analyticH (V := V) (q+1)).obj F)) :
    FiniteDimensional ℂ ((analyticH (V := V) q).obj T) := by
  let L := ComparisonPair.sections (holoSpace V)
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  let H := analyticH (V := V) q
  let δ := (ModuleCat.restrictScalars (holoScalars V)).map (D.δ hs q)
  exact finite_middle (H.map p).hom δ.hom
    (fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_δ₁ hs q)) x) hg hf

theorem onto_of_quotient_vanish (hs : (ShortComplex.mk i p w).ShortExact) (q : ℕ)
    (ht : Subsingleton ((analyticH (V := V) q).obj T)) :
    Function.Surjective ((analyticH (V := V) q).map i).hom := by
  let L := ComparisonPair.sections (holoSpace V)
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  let H := analyticH (V := V) q
  have he : Function.Exact (H.map i).hom (H.map p).hom :=
    fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_map hs q)) x
  exact fun x => (he x).mp (ht.elim _ _)

end Exact

variable {P : ℕ → _root_.Modules (holoSpace V)}

/-- Two commuting section maps in every nonnegative degree. -/
structure TwistPencil (P : ℕ → _root_.Modules (holoSpace V)) where
  a : ∀ n : ℕ, P n ⟶ P (n+1)
  b : ∀ n : ℕ, P n ⟶ P (n+1)
  comm : ∀ n : ℕ, a n ≫ b (n+1) = b n ≫ a (n+1)

namespace TwistPencil

variable (S : TwistPencil P)

/-- The direction at infinity is a. -/
def direction (z : Option ℂ) (n : ℕ) : P n ⟶ P (n+1) :=
  match z with
  | none => S.a n
  | some c => S.b n - S.a n ≫ scalarOnModule (holoStructure V) (holoScalarMap V) c (P (n+1))

theorem direction_map (q : ℕ) (z : ℂ) (n : ℕ) :
    twistMap (P := P) q (S.direction (some z)) n =
      twistMap (P := P) q S.b n - z • twistMap (P := P) q S.a n := by
  let H := analyticH (V := V) q
  let m := scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1))
  change (H.map (S.b n - S.a n ≫ m)).hom = _
  letI : ((ComparisonPair.sections (holoSpace V)).rightDerived q).Additive :=
    CategoryTheory.Functor.additive_rightDerived (ComparisonPair.sections (holoSpace V)) q
  letI : H.Additive := inferInstanceAs (CategoryTheory.Functor.Additive
    (((ComparisonPair.sections (holoSpace V)).rightDerived q) ⋙
      ModuleCat.restrictScalars (holoScalars V)))
  rw [H.map_sub, H.map_comp]
  apply LinearMap.ext
  intro x
  change (H.map (S.b n)) x - (H.map m) ((H.map (S.a n)) x) =
    (H.map (S.b n)) x - z • (H.map (S.a n)) x
  exact congrArg (fun y : twistH q P (n+1) => (H.map (S.b n)) x - y)
    (scalarOnCohomology (holoStructure V) (holoScalarMap V) z (P (n+1)) q ((H.map (S.a n)) x))

theorem cohomology_comm (q : ℕ) (n : ℕ) (x : twistH q P n) :
    twistMap (P := P) q S.b (n+1) (twistMap (P := P) q S.a n x) =
      twistMap (P := P) q S.a (n+1) (twistMap (P := P) q S.b n x) := by
  let H := analyticH (V := V) q
  have e := congrArg (fun i : P n ⟶ P (n+1+1) => H.map i) (S.comm n)
  rw [H.map_comp,H.map_comp] at e
  exact ConcreteCategory.congr_hom e x

theorem cohomology_vanish (q : ℕ) (hf : ∀ n, FiniteDimensional ℂ (twistH q P n))
    (h : ∀ z : Option ℂ, ∃ N : ℕ, ∀ n, N ≤ n →
      Function.Surjective (twistMap (P := P) q (S.direction z) n)) :
    ∃ m : ℕ, ∀ n, m ≤ n → Subsingleton (twistH q P n) := by
  apply pencil_vanish (twistH q P) (twistMap (P := P) q S.a) (twistMap (P := P) q S.b)
    hf (S.cohomology_comm q) (h none)
  intro z
  obtain ⟨N,hN⟩ := h (some z)
  refine ⟨N,fun n hn => ?_⟩
  rw [← S.direction_map q z n]
  exact hN n hn

end TwistPencil

/-- A family of short exact sequences with a specified first arrow. -/
structure PencilQuotient (P : ℕ → _root_.Modules (holoSpace V))
    (a : ∀ n : ℕ, P n ⟶ P (n+1)) where
  Q : ℕ → _root_.Modules (holoSpace V)
  p : ∀ n : ℕ, P (n+1) ⟶ Q n
  w : ∀ n, a n ≫ p n = 0
  exactSeq : ∀ n, (ShortComplex.mk (a n) (p n) (w n)).ShortExact

end QHD.StacksBridge.Analytification
