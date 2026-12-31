import QHD.StacksBridge.AnalyticLineWeights

/-! # The two Čech homotopies on the given line

All cochains use ordered indices. In the second homotopy the inner
partition operator acts on the holomorphic triple differences of the
primitives. Differentiation always follows insertion of a weight.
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

abbrev single (R : SmoothLaw E) (U : ι → Opens V) := ∀ i, C.sectionModule R (U i)

abbrev pairs (R : SmoothLaw E) (U : ι → Opens V) := ∀ j i, C.sectionModule R (U j ⊓ U i)

abbrev triples (R : SmoothLaw E) (U : ι → Opens V) :=
  ∀ k j i, C.sectionModule R (U k ⊓ (U j ⊓ U i))

/-- The coordinate projections on the nested Čech products.  Writing these
as explicit evaluations avoids ambiguous inference for nested `Pi` modules. -/
def pairProj (R : SmoothLaw E) (U : ι → Opens V) (j i : ι) :
    C.pairs R U →ₗ[ℂ] C.sectionModule R (U j ⊓ U i) where
  toFun a := a j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tripleProj (R : SmoothLaw E) (U : ι → Opens V) (k j i : ι) :
    C.triples R U →ₗ[ℂ] C.sectionModule R (U k ⊓ (U j ⊓ U i)) where
  toFun a := a k j i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (R : SmoothLaw E) (U : ι → Opens V) :
    C.single R U →ₗ[ℂ] C.pairs R U :=
  LinearMap.pi fun j => LinearMap.pi fun i =>
    (C.restrict R (inf_le_right : U j ⊓ U i ≤ U i)).comp (LinearMap.proj i) -
      (C.restrict R (inf_le_left : U j ⊓ U i ≤ U j)).comp (LinearMap.proj j)

def deltaPair (R : SmoothLaw E) (U : ι → Opens V) :
    C.pairs R U →ₗ[ℂ] C.triples R U :=
  LinearMap.pi fun k => LinearMap.pi fun j => LinearMap.pi fun i =>
    (C.restrict R (inf_le_right : U k ⊓ (U j ⊓ U i) ≤ U j ⊓ U i)).comp
        (C.pairProj R U j i) -
      (C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_right : U j ⊓ U i ≤ U i))).comp
        (C.pairProj R U k i) +
      (C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_left : U j ⊓ U i ≤ U j))).comp
        (C.pairProj R U k j)

def insert (R : SmoothLaw E) : C.single R U →ₗ[ℂ] C.sectionModule R ⊤ :=
  (C.mix p R ⊤).comp (LinearMap.pi fun i =>
    (C.restrict R (inf_le_left : U i ⊓ ⊤ ≤ U i)).comp (LinearMap.proj i))

def insertPair (R : SmoothLaw E) : C.pairs R U →ₗ[ℂ] C.single R U :=
  LinearMap.pi fun i => (C.mix p R (U i)).comp
    (LinearMap.pi fun j => C.pairProj R U j i)

def insertTriple (R : SmoothLaw E) : C.triples R U →ₗ[ℂ] C.pairs R U :=
  LinearMap.pi fun j => LinearMap.pi fun i => (C.mix p R (U j ⊓ U i)).comp
    (LinearMap.pi fun k => C.tripleProj R U k j i)

def dSingle {d : SmoothOperator R S} (h : Compatible d) (U : ι → Opens V) :
    C.single R U →ₗ[ℂ] C.single S U :=
  LinearMap.pi fun i => (C.derivative h (U i)).comp (LinearMap.proj i)

def dPair {d : SmoothOperator R S} (h : Compatible d) (U : ι → Opens V) :
    C.pairs R U →ₗ[ℂ] C.pairs S U :=
  LinearMap.pi fun j => LinearMap.pi fun i =>
    (C.derivative h (U j ⊓ U i)).comp (C.pairProj R U j i)

theorem delta_at (a : C.single R U) (j i : ι) :
    C.delta R U a j i = C.restrict R (inf_le_right : U j ⊓ U i ≤ U i) (a i) -
      C.restrict R (inf_le_left : U j ⊓ U i ≤ U j) (a j) := rfl

theorem deltaPair_at (a : C.pairs R U) (k j i : ι) :
    C.deltaPair R U a k j i =
      C.restrict R (inf_le_right : U k ⊓ (U j ⊓ U i) ≤ U j ⊓ U i) (a j i) -
      C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_right : U j ⊓ U i ≤ U i)) (a k i) +
      C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_left : U j ⊓ U i ≤ U j)) (a k j) := by
  rfl

theorem delta_sq (a : C.single R U) : C.deltaPair R U (C.delta R U a) = 0 := by
  funext k j i
  rw [C.deltaPair_at,C.delta_at,C.delta_at,C.delta_at,map_sub,map_sub,map_sub]
  simp only [C.restrict_restrict,Pi.zero_apply]
  abel

theorem d_delta {d : SmoothOperator R S} (h : Compatible d) (a : C.single R U) :
    C.dPair h U (C.delta R U a) = C.delta S U (C.dSingle h U a) := by
  funext j i
  change C.derivative h _ (C.delta R U a j i) = _
  rw [C.delta_at,C.delta_at,map_sub,C.derivative_res,C.derivative_res] <;> rfl

theorem d_deltaPair {d : SmoothOperator R S} (h : Compatible d) (b : C.pairs R U)
    (k j i : ι) :
    C.derivative h _ (C.deltaPair R U b k j i) = C.deltaPair S U (C.dPair h U b) k j i := by
  rw [C.deltaPair_at,C.deltaPair_at,map_add,map_sub,C.derivative_res,C.derivative_res,
    C.derivative_res] <;> rfl

theorem contract_single (a : C.single R U) (i : ι) :
    C.insertPair p R (C.delta R U a) i =
      a i - C.restrict R (le_top : U i ≤ ⊤) (C.insert p R a) := by
  let f (j : ι) := C.restrict R (inf_le_right : U j ⊓ U i ≤ U i) (a i)
  let g (j : ι) := C.restrict R (inf_le_left : U j ⊓ U i ≤ U j) (a j)
  let t (j : ι) := C.restrict R (inf_le_left : U j ⊓ ⊤ ≤ U j) (a j)
  change C.mix p R (U i) (f - g) = a i - C.restrict R le_top (C.mix p R ⊤ t)
  rw [map_sub,C.mix_res]
  exact congrArg (fun z => z - C.mix p R (U i) g) (C.mix_res_self p (R := R) (B := U i) (a i))

theorem contract_pair (b : C.pairs R U) :
    C.delta R U (C.insertPair p R b) + C.insertTriple p R (C.deltaPair R U b) = b := by
  funext j i
  let D := U j ⊓ U i
  let f (k : ι) := C.restrict R (inf_le_right : U k ⊓ D ≤ D) (b j i)
  let g (k : ι) :=
    C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_right : D ≤ U i)) (b k i)
  let h (k : ι) :=
    C.restrict R (inf_le_inf (le_refl (U k)) (inf_le_left : D ≤ U j)) (b k j)
  change C.delta R U (C.insertPair p R b) j i + C.mix p R D (f - g + h) = b j i
  rw [C.delta_at]
  change C.restrict R (inf_le_right : D ≤ U i) (C.mix p R (U i) (fun k => b k i)) -
    C.restrict R (inf_le_left : D ≤ U j) (C.mix p R (U j) (fun k => b k j)) +
      C.mix p R D (f - g + h) = b j i
  rw [C.mix_res,C.mix_res,map_add,map_sub]
  have e : C.mix p R D f = b j i := C.mix_res_self p _
  change C.mix p R D g - C.mix p R D h +
    (C.mix p R D f - C.mix p R D g + C.mix p R D h) = b j i
  rw [e]
  abel

theorem second_formula (a : C.single oneLaw U) (b : C.pairs zeroLaw U)
    (hb : C.dPair first_compatible U b = C.delta oneLaw U a) :
    C.delta oneLaw U (a - C.dSingle first_compatible U (C.insertPair p zeroLaw b)) =
      C.dPair first_compatible U (C.insertTriple p zeroLaw (C.deltaPair zeroLaw U b)) := by
  rw [map_sub,← C.d_delta,← hb,sub_eq_iff_eq_add]
  rw [← map_add,add_comm,C.contract_pair]

theorem closed_triples (a : C.single oneLaw U) (b : C.pairs zeroLaw U)
    (hb : C.dPair first_compatible U b = C.delta oneLaw U a) (k j i : ι) :
    C.derivative first_compatible _ (C.deltaPair zeroLaw U b k j i) = 0 := by
  rw [C.d_deltaPair,hb,C.delta_sq] <;> rfl

end LineCover

end QHD.StacksBridge.Analytification
