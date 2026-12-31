import QHD.StacksBridge.AnalyticLineResolution

/-! # The two quotients of global smooth forms

Degree one uses smooth closed pairs. The boundary test in both degrees
is an equality of sections on the entire manifold.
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

abbrev lineGlobal (N : _root_.Modules (holoSpace V)) : ModuleCat.{0} ℂ :=
  (ModuleCat.restrictScalars (holoScalars V)).obj (N.val.obj (op ⊤))

abbrev globalMap {N P : _root_.Modules (holoSpace V)} (u : N ⟶ P) :
    lineGlobal N →ₗ[ℂ] lineGlobal P :=
  ((ModuleCat.restrictScalars (holoScalars V)).map (u.val.app (op ⊤))).hom

def atZero (N : _root_.Modules (holoSpace V)) :
    (analyticH (V := V) 0).obj N ≃ₗ[ℂ] lineGlobal N :=
  sectionsH_zero (holoStructure V) (holoScalars V) N

theorem atZero_natural {N P : _root_.Modules (holoSpace V)} (u : N ⟶ P)
    (a : (analyticH (V := V) 0).obj N) :
    atZero P (((analyticH (V := V) 0).map u) a) = globalMap u (atZero N a) := by
  let L := _root_.SheafOfModules.evaluation (ringCatSheaf (holoSpace V)) (op ⊤)
  exact ConcreteCategory.congr_hom (L.rightDerivedZeroIsoSelf.hom.naturality u) a

abbrev closedForms : Submodule ℂ (lineGlobal (C.smooth oneLaw)) :=
  LinearMap.ker (globalMap C.d₁)

def incl :
    lineGlobal C.closedOne →ₗ[ℂ] C.closedForms :=
  (globalMap (kernel.ι C.d₁)).codRestrict C.closedForms (fun a =>
    show globalMap C.d₁ (globalMap (kernel.ι C.d₁) a) = 0 from
      congrArg (fun t : C.closedOne ⟶ C.smooth twoLaw => globalMap t a) (kernel.condition C.d₁))

theorem incl_bijective : Function.Bijective C.incl := by
  constructor
  · intro a b h
    exact mono_secMap (kernel.ι C.d₁) ⊤ (congrArg Subtype.val h)
  · intro x
    let L := _root_.SheafOfModules.evaluation (ringCatSheaf (holoSpace V)) (op ⊤)
    have h := (ShortComplex.kernelSequence_exact C.d₁).map_of_mono_of_preservesKernel
      L inferInstance inferInstance
    have e := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h
    obtain ⟨y,hy⟩ := (e x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩

def oneRealization :
    (analyticH (V := V) 0).obj C.closedOne ≃ₗ[ℂ] C.closedForms :=
  (atZero C.closedOne).trans (LinearEquiv.ofBijective C.incl C.incl_bijective)

theorem one_realization_map (x : (analyticH (V := V) 0).obj (C.smooth zeroLaw)) :
    (C.oneRealization (((analyticH (V := V) 0).map C.toClosed) x)).val =
      globalMap C.d₀ (atZero (C.smooth zeroLaw) x) := by
  change globalMap (kernel.ι C.d₁)
    (atZero C.closedOne (((analyticH (V := V) 0).map C.toClosed) x)) = _
  rw [atZero_natural]
  exact congrArg (fun f : C.smooth zeroLaw ⟶ C.smooth oneLaw =>
    globalMap f (atZero (C.smooth zeroLaw) x)) C.toClosed_ι

variable [CompactSpace V] [T2Space V]

theorem present_one :
    ∃ π : C.closedForms →ₗ[ℂ] (analyticH (V := V) 1).obj M,
      Function.Surjective π ∧ ∀ x, π x = 0 ↔
        ∃ y : lineGlobal (C.smooth zeroLaw), globalMap C.d₀ y = x.val := by
  obtain ⟨δ,hd,he⟩ := C.one_quotient
  refine ⟨δ.comp C.oneRealization.symm.toLinearMap,hd.comp C.oneRealization.symm.surjective,?_⟩
  intro x
  change δ (C.oneRealization.symm x) = 0 ↔ _
  rw [he (C.oneRealization.symm x)]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨atZero _ y,?_⟩
    rw [← C.one_realization_map,hy,LinearEquiv.apply_symm_apply]
  · rintro ⟨y,hy⟩
    refine ⟨(atZero (C.smooth zeroLaw)).symm y,C.oneRealization.injective ?_⟩
    apply Subtype.ext
    rw [C.one_realization_map,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,hy]

theorem present_two :
    ∃ π : lineGlobal (C.smooth twoLaw) →ₗ[ℂ] (analyticH (V := V) 2).obj M,
      Function.Surjective π ∧ Function.Exact (globalMap C.d₁) π := by
  obtain ⟨δ,hd,he⟩ := C.two_quotient
  let e := atZero (C.smooth twoLaw)
  refine ⟨δ.comp e.symm.toLinearMap,hd.comp e.symm.surjective,?_⟩
  intro x
  change δ (e.symm x) = 0 ↔ _
  rw [he (e.symm x)]
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨atZero (C.smooth oneLaw) y,?_⟩
    rw [← atZero_natural,hy]
    exact e.apply_symm_apply _
  · rintro ⟨y,hy⟩
    refine ⟨(atZero (C.smooth oneLaw)).symm y,e.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact (atZero_natural C.d₁ _).trans (by rw [LinearEquiv.apply_symm_apply,hy])

end LineCover

end QHD.StacksBridge.Analytification
