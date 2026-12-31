import QHD.StacksBridge.AnalyticLineCech
import QHD.StacksBridge.AnalyticLineNorm

/-! # Representatives of the same Dolbeault classes on a surface

The correction maps are defined globally as subtraction of a boundary.
Their restrictions admit formulas in terms only of holomorphic cochains.
Both assertions refer to the same maps on the actual smooth sections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
    {M : _root_.Modules (holoSpace V)} {A B D : Opens V}

open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace LineCover

variable (C : LineCover M) [IsManifold 𝓘(ℂ,CPlane) ∞ V]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
  {R : SmoothLaw E} {S : SmoothLaw F}
  {ι : Type} [Fintype ι] {U : ι → Opens V}

open Filter IsManifold
attribute [local instance] real_surface

variable (p : Weights U)

def boundary : C.sectionModule zeroLaw ⊤ →ₗ[ℂ] C.closedForms :=
  (C.derivative first_compatible ⊤).codRestrict C.closedForms (fun a =>
    show C.derivative last_compatible ⊤ (C.derivative first_compatible ⊤ a) = 0 from
      C.derivative_sq a)

abbrev OneSolver (C : LineCover M) (U : ι → Opens V) :=
  C.closedForms →ₗ[ℂ] C.single zeroLaw U

abbrev TwoSolver (C : LineCover M) (U : ι → Opens V) :=
  C.sectionModule twoLaw ⊤ →ₗ[ℂ] C.single oneLaw U

abbrev OverlapSolver (C : LineCover M) (U : ι → Opens V) :=
  C.sectionModule twoLaw ⊤ →ₗ[ℂ] C.pairs zeroLaw U

def SolvesOne (γ : C.OneSolver U) : Prop :=
  ∀ x i, C.derivative first_compatible (U i) (γ x i) =
    C.restrict oneLaw (le_top : U i ≤ ⊤) x.val

def SolvesTwo (γ : C.TwoSolver U) : Prop :=
  ∀ x i, C.derivative last_compatible (U i) (γ x i) =
    C.restrict twoLaw (le_top : U i ≤ ⊤) x

def SolvesOverlaps (γ : C.TwoSolver U) (β : C.OverlapSolver U) : Prop :=
  ∀ x, C.dPair first_compatible U (β x) = C.delta oneLaw U (γ x)

def adjustOne (γ : C.OneSolver U) : C.closedForms →ₗ[ℂ] C.closedForms :=
  LinearMap.id - C.boundary.comp ((C.insert p zeroLaw).comp γ)

def correctedPairs (γ : C.TwoSolver U) (β : C.OverlapSolver U) : C.TwoSolver U :=
  γ - (C.dSingle first_compatible U).comp ((C.insertPair p zeroLaw).comp β)

def adjustTwo (γ : C.TwoSolver U) (β : C.OverlapSolver U) :
    C.sectionModule twoLaw ⊤ →ₗ[ℂ] C.sectionModule twoLaw ⊤ :=
  LinearMap.id - (C.derivative last_compatible ⊤).comp
    ((C.insert p oneLaw).comp (C.correctedPairs p γ β))

theorem closed_pairs {γ : C.OneSolver U} (h : C.SolvesOne γ) (x : C.closedForms) (j i : ι) :
    C.derivative first_compatible _ (C.delta zeroLaw U (γ x) j i) = 0 := by
  rw [C.delta_at,map_sub,C.derivative_res,C.derivative_res,h x i,h x j,
    C.restrict_restrict,C.restrict_restrict,sub_self]

theorem adjustOne_local {γ : C.OneSolver U} (h : C.SolvesOne γ) (x : C.closedForms) (i : ι) :
    C.restrict oneLaw (le_top : U i ≤ ⊤) (C.adjustOne p γ x).val =
      C.derivative first_compatible (U i) (C.insertPair p zeroLaw (C.delta zeroLaw U (γ x)) i) := by
  -- Keep subtraction in the closed-form module, not in two presentations of
  -- the ambient module of global sections.
  let r : C.closedForms →ₗ[ℂ] C.sectionModule oneLaw (U i) :=
    (C.restrict oneLaw (le_top : U i ≤ ⊤)).comp
      (show C.closedForms →ₗ[ℂ] C.sectionModule oneLaw ⊤ from C.closedForms.subtype)
  let d := C.derivative first_compatible (U i)
  have hx : r x = d (γ x i) := (h x i).symm
  have hb : r (C.boundary (C.insert p zeroLaw (γ x))) =
      d (C.restrict zeroLaw (le_top : U i ≤ ⊤) (C.insert p zeroLaw (γ x))) :=
    (C.derivative_res first_compatible (le_top : U i ≤ ⊤)
      (C.insert p zeroLaw (γ x))).symm
  change r (x - C.boundary (C.insert p zeroLaw (γ x))) =
    d (C.insertPair p zeroLaw (C.delta zeroLaw U (γ x)) i)
  have hc : C.insertPair p zeroLaw (C.delta zeroLaw U (γ x)) i =
      γ x i - C.restrict zeroLaw (le_top : U i ≤ ⊤) (C.insert p zeroLaw (γ x)) :=
    C.contract_single p (R := zeroLaw) (γ x) i
  exact (r.map_sub _ _).trans ((congrArg₂ (· - ·) hx hb).trans
    ((d.map_sub _ _).symm.trans (congrArg (fun z => d z) hc.symm)))

theorem adjustTwo_local {γ : C.TwoSolver U} {β : C.OverlapSolver U}
    (h : C.SolvesTwo γ) (b : C.SolvesOverlaps γ β) (x : C.sectionModule twoLaw ⊤) (i : ι) :
    C.restrict twoLaw (le_top : U i ≤ ⊤) (C.adjustTwo p γ β x) =
      C.derivative last_compatible (U i) (C.insertPair p oneLaw
        (C.dPair first_compatible U (C.insertTriple p zeroLaw (C.deltaPair zeroLaw U (β x)))) i) := by
  let v := C.correctedPairs p γ β x
  have e : C.delta oneLaw U v = C.dPair first_compatible U
      (C.insertTriple p zeroLaw (C.deltaPair zeroLaw U (β x))) :=
    C.second_formula p (γ x) (β x) (b x)
  have f : C.derivative last_compatible (U i) (v i) =
      C.restrict twoLaw (le_top : U i ≤ ⊤) x := by
    change C.derivative last_compatible (U i)
      (γ x i - C.derivative first_compatible (U i) (C.insertPair p zeroLaw (β x) i)) = _
    rw [map_sub,C.derivative_sq,sub_zero,h x i]
  change C.restrict twoLaw (le_top : U i ≤ ⊤)
    (x - C.derivative last_compatible ⊤ (C.insert p oneLaw v)) = _
  rw [← e,C.contract_single,map_sub,map_sub,f,C.derivative_res]

theorem adjustOne_same (γ : C.OneSolver U) (x : C.closedForms) :
    ∃ a : lineGlobal (C.smooth zeroLaw),
      globalMap C.d₀ a = (x - C.adjustOne p γ x).val := by
  refine ⟨C.insert p zeroLaw (γ x),?_⟩
  change _ = (x - (x - C.boundary (C.insert p zeroLaw (γ x)))).val
  rw [sub_sub_cancel] <;> rfl

theorem adjustTwo_same (γ : C.TwoSolver U) (β : C.OverlapSolver U) (x : C.sectionModule twoLaw ⊤) :
    ∃ a : lineGlobal (C.smooth oneLaw),
      globalMap C.d₁ a = x - C.adjustTwo p γ β x := by
  let v := C.insert p oneLaw (C.correctedPairs p γ β x)
  exact ⟨v,(sub_sub_cancel x (C.derivative last_compatible ⊤ v)).symm⟩

-- Prove the compact-operator argument with abstract module types.  In
-- particular, do not reduce sheaf cohomology or the sampling space while
-- elaborating continuity, the class map, or linear-map subtraction.
private theorem finite_of_sampled_correction
    {P X H : Type} [AddCommGroup P] [Module ℂ P]
    [NormedAddCommGroup X] [NormedSpace ℂ X]
    [AddCommGroup H] [Module ℂ H]
    (e : P ≃ₗ[ℂ] X) (s : P →ₗ[ℂ] P)
    (K : X →ₗ[ℂ] X) (hk : IsCompactOperator K)
    (hK : ∀ x : X, K x = e (s (e.symm x)))
    (π : P →ₗ[ℂ] H) (hπ : Function.Surjective π)
    (hs : ∀ a : P, π (a - s a) = 0) : FiniteDimensional ℂ H := by
  have hcont : Continuous ⇑K := IsCompactOperator.continuous (f := K) hk
  let T : X →L[ℂ] X := ⟨K,hcont⟩
  have hT : IsCompactOperator T := hk
  let q : X →ₗ[ℂ] H := π.comp e.symm.toLinearMap
  have hq : Function.Surjective q := hπ.comp e.symm.surjective
  refine finite_of_compact_representatives T hT q hq ?_
  intro x
  change π (e.symm (K x)) = π (e.symm x)
  rw [hK x,e.symm_apply_apply]
  have he : π (e.symm x) = π (s (e.symm x)) :=
    sub_eq_zero.mp ((π.map_sub _ _).symm.trans (hs (e.symm x)))
  exact he.symm

namespace Windows

variable {C} (W : C.Windows) [CompactSpace V] [T2Space V]

attribute [local instance] compactSpace_piece

def sampledOne (γ : C.OneSolver U) :
    LinearMap.range W.closedSample →ₗ[ℂ] LinearMap.range W.closedSample :=
  W.oneSpace.toLinearMap.comp ((C.adjustOne p γ).comp W.oneSpace.symm.toLinearMap)

def sampledTwo (γ : C.TwoSolver U) (β : C.OverlapSolver U) :
    LinearMap.range (W.sample twoLaw) →ₗ[ℂ] LinearMap.range (W.sample twoLaw) :=
  W.twoSpace.toLinearMap.comp ((C.adjustTwo p γ β).comp W.twoSpace.symm.toLinearMap)

theorem one_finite (γ : C.OneSolver U) (hk : IsCompactOperator (W.sampledOne p γ)) :
    FiniteDimensional ℂ ((analyticH (V := V) 1).obj M) := by
  obtain ⟨π,hπ,ker⟩ := C.present_one
  have hs (a : C.closedForms) : π (a - C.adjustOne p γ a) = 0 :=
    (ker (a - C.adjustOne p γ a)).mpr (C.adjustOne_same p γ a)
  have hK (x : LinearMap.range W.closedSample) :
      W.sampledOne p γ x = W.oneSpace (C.adjustOne p γ (W.oneSpace.symm x)) := rfl
  exact finite_of_sampled_correction
    (P := ↥C.closedForms) (X := ↥(LinearMap.range W.closedSample))
    (H := ↥((analyticH (V := V) 1).obj M))
    W.oneSpace (C.adjustOne p γ) (W.sampledOne p γ) hk hK π hπ hs

theorem two_finite (γ : C.TwoSolver U) (β : C.OverlapSolver U)
    (hk : IsCompactOperator (W.sampledTwo p γ β)) :
    FiniteDimensional ℂ ((analyticH (V := V) 2).obj M) := by
  obtain ⟨π,hπ,ker⟩ := C.present_two
  have hcont : Continuous ⇑(W.sampledTwo p γ β) := hk.continuous
  let T : LinearMap.range (W.sample twoLaw) →L[ℂ] LinearMap.range (W.sample twoLaw) :=
    ⟨W.sampledTwo p γ β,hcont⟩
  apply finite_of_compact_representatives T hk (π.comp W.twoSpace.symm.toLinearMap)
    (hπ.comp W.twoSpace.symm.surjective)
  intro x
  let a : lineGlobal (C.smooth twoLaw) := W.twoSpace.symm x
  let b : lineGlobal (C.smooth twoLaw) := C.adjustTwo p γ β a
  have e : π (a - b) = 0 := (ker (a - b)).mpr (C.adjustTwo_same p γ β a)
  have heq : π a = π b := sub_eq_zero.mp ((π.map_sub a b).symm.trans e)
  change π (W.twoSpace.symm (W.twoSpace b)) = π a
  exact (congrArg (fun z => π z) (W.twoSpace.symm_apply_apply b)).trans heq.symm

end Windows

end LineCover

end QHD.StacksBridge.Analytification
