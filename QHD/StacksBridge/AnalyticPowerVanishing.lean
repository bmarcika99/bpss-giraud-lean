import QHD.StacksBridge.AnalyticFirstInjectivity
import QHD.StacksBridge.RingedComparisonShift
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.DerivedFunctorAdditive

/-! # Auxiliary powers in the two comparison sequences

The algebraic vanishing follows from the Serre theorem already used for
the Noether formula. On the analytic side only degrees one and two of
the chosen sequence of modules are used. The bounds on the two spaces
can be different.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Stacks.StandardDerivedModel

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open Stacks.Ample

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

section Sums

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- A retract of a finite sum. No choice of a particular biproduct model is needed. -/
def FiniteSummand (U M : C) : Prop :=
  ∃ (n : ℕ) (p : Fin n → (M ⟶ U)) (i : Fin n → (U ⟶ M)), ∑ k, p k ≫ i k = 𝟙 M

theorem finiteSummand_copies (U : C) (I : Type) [Finite I] [HasBiproduct (fun _ : I => U)] :
    FiniteSummand U (biproduct (fun _ : I => U)) := by
  classical
  letI := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  let B := fun _ : I => U
  refine ⟨Fintype.card I, fun i => biproduct.π B (e i), fun i => biproduct.ι B (e i), ?_⟩
  exact (Equiv.sum_comp e (fun i => biproduct.π B i ≫ biproduct.ι B i)).trans
    (biproduct.total (f := B))

theorem finiteSummand_vanish (L : C ⥤ D) [L.Additive] {U M : C}
    (h : FiniteSummand U M) (hz : IsZero (L.obj U)) : IsZero (L.obj M) := by
  obtain ⟨n,p,i,e⟩ := h
  rw [IsZero.iff_id_eq_zero]
  rw [← L.map_id, ← e, L.map_sum]
  exact Finset.sum_eq_zero fun k _ => by
    rw [Functor.map_comp, hz.eq_of_src (L.map (i k)) 0, comp_zero]

end Sums

-- Keep additivity of the right derived functor explicit, before specializing
-- to the concrete categories of modules on ringed spaces.
theorem finiteSummand_rightDerived_vanish {C D : Type*}
    [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasInjectiveResolutions C] (L : C ⥤ D) [L.Additive] (q : ℕ)
    {U M : C} (h : FiniteSummand U M) (hz : IsZero ((L.rightDerived q).obj U)) :
    IsZero ((L.rightDerived q).obj M) :=
  @finiteSummand_vanish C D _ _ _ _ (L.rightDerived q)
    (CategoryTheory.Functor.additive_rightDerived L q) U M h hz

/-- On a projective surface the algebraic bound is unconditional for
any specified ample line bundle. -/
theorem algebraic_powers_acyclic {Y : Scheme.{0}} (r : Y ⟶ complexSpec) [IsProper r]
    (L : Y.Modules) [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 0 < q →
      IsZero (((ComparisonPair.sections Y.toRingedSpace).rightDerived q).obj
        (tensorPowModule Y L (n : ℤ))) := by
  letI := SurfaceRR.unit_coherent r
  obtain ⟨N, hN⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist
      r (SurfaceRR.unit Y) L hL
  refine ⟨N, fun n hn q hq => ?_⟩
  let T := tensorPowModule Y L (n : ℤ)
  let e : SurfaceRR.tensor (SurfaceRR.unit Y) T ≅ T :=
    Stacks.SheafOfModules.Invertible.tensorProductLeftUnitor Y.presheaf Y.ringCatIsSheaf T
  have hz : IsZero (((OpenCech.ev Y ⊤).rightDerived q).obj
      (SurfaceRR.tensor (SurfaceRR.unit Y) T)) :=
    (Stacks.Cohomology.ModuleComparison.isZero_rightDerived_evaluation_iff_isZero_hgroup
      Y.ringCatSheaf ⊤ q _).mpr (hN n q hn hq)
  exact hz.of_iso (((OpenCech.ev Y ⊤).rightDerived q).mapIso e.symm)

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace)

/-- A regular frame gives a holomorphic frame over its preimage. -/
def FramedPair (X : ComparisonPair f) : Prop :=
  ∃ n : ℕ, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0}
    (R := Y.ringCatSheaf) X.lower n ∧
    BundleFrames f (F := X.lower) (M := X.upper) X.arrow n

theorem framed_zero (hf : ∀ U, Function.Injective (holomorphicValue f U))
    (hp : AlgebraizesPoles f) {X : ComparisonPair f} (h : FramedPair f X) :
    Function.Bijective (X.comparison 0) := by
  obtain ⟨n,hF,hs⟩ := h
  apply X.comparison_zero
  exact bundle_global_bijective f (F := X.lower) (M := X.upper) X.arrow hF hs hf hp

/-- Only powers of one analytic line bundle are needed in the intended
application. Its realization may use any family of isomorphic models. -/
def AnalyticPowerVanishing (P : ℕ → _root_.Modules (holoSpace V)) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ q : ℕ, 0 < q → q ≤ 2 →
    IsZero (((ComparisonPair.sections (holoSpace V)).rightDerived q).obj (P n))

/-- The extension is required at arbitrarily large degrees. The
condition on the quotient records whether another embedding is needed. -/
def HighEmbedding (L : Y.Modules) [IsInvertibleModule Y L]
    (P : ℕ → _root_.Modules (holoSpace V)) (X : ComparisonPair f)
    (further : ComparisonPair f → Prop) : Prop :=
  ∀ N : ℕ, ∃ d : ℕ, N ≤ d ∧ ∃ M Z : ComparisonPair f,
    Nonempty (ComparisonPair.Extension X M Z) ∧ FramedPair f M ∧ FramedPair f Z ∧
      FiniteSummand (tensorPowModule Y L (d : ℤ)) M.lower ∧
      FiniteSummand (P d) M.upper ∧ further Z

def TwoEmbeddings (L : Y.Modules) [IsInvertibleModule Y L]
    (P : ℕ → _root_.Modules (holoSpace V)) (X : ComparisonPair f) : Prop :=
  HighEmbedding f L P X (fun Z => HighEmbedding f L P Z (fun _ => True))

theorem choose_acyclic_embedding (r : Y ⟶ complexSpec) [IsProper r]
    {L : Y.Modules} [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L)
    {P : ℕ → _root_.Modules (holoSpace V)} (hv : AnalyticPowerVanishing P)
    {X : ComparisonPair f} {further : ComparisonPair f → Prop} (h : HighEmbedding f L P X further) :
    ∃ (M Z : ComparisonPair f) (S : ComparisonPair.Extension X M Z),
      FramedPair f M ∧ FramedPair f Z ∧ further Z ∧ S.Kills 1 ∧ S.Kills 2 ∧
        Subsingleton ((ComparisonPair.throughImage f 1).obj M.upper) := by
  obtain ⟨a, ha⟩ := algebraic_powers_acyclic r L hL
  obtain ⟨b, hb⟩ := hv
  obtain ⟨d,hd,M,Z,⟨S⟩,hm,hz,hl,hu,hn⟩ := h (max a b)
  have low (q : ℕ) (hq : 0 < q) :
      IsZero (((ComparisonPair.sections Y.toRingedSpace).rightDerived q).obj M.lower) :=
    finiteSummand_rightDerived_vanish (ComparisonPair.sections Y.toRingedSpace) q
      hl (ha d ((le_max_left a b).trans hd) q hq)
  have up (q : ℕ) (hq : 0 < q) (hq' : q ≤ 2) :
      IsZero (((ComparisonPair.sections (holoSpace V)).rightDerived q).obj M.upper) :=
    finiteSummand_rightDerived_vanish (ComparisonPair.sections (holoSpace V)) q
      hu (hb d ((le_max_right a b).trans hd) q hq hq')
  have u₁ := up 1 (by decide) (by decide)
  refine ⟨M, Z, S, hm, hz, hn, S.kills_of_acyclic 1 (low 1 (by decide)) u₁,
    S.kills_of_acyclic 2 (low 2 (by decide)) (up 2 (by decide) (by decide)), ?_⟩
  have e := (ComparisonPair.throughImageIso f 1).app M.upper
  have hs : Subsingleton ((Stacks.Cohomology.restrictGlobalScalars f).obj
      (((ComparisonPair.sections (holoSpace V)).rightDerived 1).obj M.upper)) := by
    change Subsingleton (((ComparisonPair.sections (holoSpace V)).rightDerived 1).obj M.upper)
    exact ModuleCat.subsingleton_of_isZero u₁
  exact ModuleCat.subsingleton_of_isZero
    ((ModuleCat.isZero_iff_subsingleton.mpr hs).of_iso e.symm)

theorem comparison_from_two_embeddings (r : Y ⟶ complexSpec) [IsProper r]
    (hf : ∀ U, Function.Injective (holomorphicValue f U)) (hp : AlgebraizesPoles f)
    {L : Y.Modules} [IsInvertibleModule Y L] (hL : Stacks.Ample.IsAmple Y L)
    {P : ℕ → _root_.Modules (holoSpace V)} (hv : AnalyticPowerVanishing P)
    {X : ComparisonPair f} (h : TwoEmbeddings f L P X) :
    Function.Bijective (ringedCohomologyMap f X.arrow 1) ∧
    Function.Bijective (ringedCohomologyMap f X.arrow 2) := by
  unfold TwoEmbeddings at h
  obtain ⟨M,Z,S,hm,hz,hn,h₁,h₂,hu⟩ := choose_acyclic_embedding f r hL hv h
  obtain ⟨M',Z',T,hm',hz',_,ht,_,_⟩ := choose_acyclic_embedding f r hL hv hn
  have hz₁ := T.shift 0 ht (framed_zero f hf hp hm').2 (framed_zero f hf hp hz')
  have onto : Function.Surjective (M.comparison 1) := fun y => ⟨0, hu.elim _ y⟩
  exact ⟨X.ringed_bijective 1 (S.shift 0 h₁ (framed_zero f hf hp hm).2 (framed_zero f hf hp hz)),
    X.ringed_bijective 2 (S.shift 1 h₂ onto hz₁)⟩

end QHD.StacksBridge.Analytification
