import QHD.StacksBridge.AnalyticLineExact
import QHD.StacksBridge.AnalyticSoftFiniteness

/-! # Two short exact sequences of holomorphic modules

The first target is the actual kernel of the second differential. Both
sequences use the original line module, with no choice of a resolution
among the inputs.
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

section Local

variable {N P : _root_.Modules (holoSpace V)}

theorem mono_secMap (p : M ⟶ N) [CategoryTheory.Mono p] (U : Opens V) :
    Function.Injective (secMap p U) := by
  let L := _root_.SheafOfModules.evaluation (ringCatSheaf (holoSpace V)) (op U)
  exact (ModuleCat.mono_iff_injective (L.map p)).mp (L.map_mono p)

theorem epi_of_local_secMap (p : M ⟶ N)
    (h : ∀ (U : Opens V) (a : analyticSections N U) (x : V), x ∈ U →
      ∃ (D : Opens V) (k : D ≤ U), x ∈ D ∧ ∃ b : analyticSections M D,
        secMap p D b = secRes N k a) : Epi p := by
  constructor
  intro T f g e
  apply secMap_ext
  intro U a
  have hs : TopCat.Presheaf.IsSheaf (X := V) T.val.presheaf := T.isSheaf
  apply TopCat.Presheaf.IsSheaf.section_ext hs
  intro x hx
  obtain ⟨D,k,hD,b,hb⟩ := h U a x hx
  refine ⟨D,k,hD,?_⟩
  change secRes T k (secMap f U a) = secRes T k (secMap g U a)
  rw [← secMap_res,← secMap_res,← hb]
  exact congrArg (fun t : M ⟶ T => secMap t D b) e

theorem exact_of_local_secMap {i : M ⟶ N} {p : N ⟶ P} (w : i ≫ p = 0)
    (h : ∀ (U : Opens V) (a : analyticSections N U), secMap p U a = 0 →
      ∀ (x : V), x ∈ U → ∃ (D : Opens V) (k : D ≤ U), x ∈ D ∧
        ∃ b : analyticSections M D, secMap i D b = secRes N k a) :
    (ShortComplex.mk i p w).Exact := by
  apply (ShortComplex.exact_iff_epi_kernel_lift _).mpr
  change Epi (kernel.lift p i w)
  apply epi_of_local_secMap
  intro U t x hx
  let j := kernel.ι p
  let a := secMap j U t
  have h₀ : secMap p U a = 0 :=
    congrArg (fun f : kernel p ⟶ P => secMap f U t) (kernel.condition p)
  obtain ⟨D,k,hD,b,hb⟩ := h U a h₀ x hx
  refine ⟨D,k,hD,b,mono_secMap j D ?_⟩
  rw [secMap_res]
  have e : secMap j D (secMap (kernel.lift p i w) D b) = secMap i D b :=
    congrArg (fun f : M ⟶ N => secMap f D b) (kernel.lift_ι p i w)
  exact e.trans hb

end Local

namespace LineCover

variable [IsManifold 𝓘(ℂ,CPlane) ∞ V] (C : LineCover M)

abbrev closedOne : _root_.Modules (holoSpace V) := kernel C.d₁

abbrev toClosed : C.smooth zeroLaw ⟶ C.closedOne :=
  kernel.lift C.d₁ C.d₀ C.square_zero

theorem toClosed_ι : C.toClosed ≫ kernel.ι C.d₁ = C.d₀ := kernel.lift_ι _ _ _

theorem aug_toClosed : C.aug ≫ C.toClosed = 0 := by
  apply (cancel_mono (kernel.ι C.d₁)).mp
  rw [Category.assoc,C.toClosed_ι,C.aug_zero,zero_comp]

theorem exact_first : (ShortComplex.mk C.aug C.toClosed C.aug_toClosed).ShortExact := by
  have h : (ShortComplex.mk C.d₀ C.d₁ C.square_zero).Exact :=
    exact_of_local_secMap C.square_zero (fun U a ha x hx => C.local_one (B := U) a ha x hx)
  refine { mono_f := C.aug_mono
           epi_g := (ShortComplex.exact_iff_epi_kernel_lift _).mp h
           exact := exact_of_local_secMap C.aug_toClosed ?_ }
  intro U a ha x hx
  refine C.local_zero (B := U) a ?_ x hx
  have e : secMap (kernel.ι C.d₁) U (secMap C.toClosed U a) = secMap C.d₀ U a :=
    congrArg (fun t : C.smooth zeroLaw ⟶ C.smooth oneLaw => secMap t U a) C.toClosed_ι
  change secMap C.d₀ U a = 0
  rw [← e,ha,map_zero]

theorem exact_last : (ShortComplex.kernelSequence C.d₁).ShortExact :=
  { exact := ShortComplex.kernelSequence_exact C.d₁
    epi_g := epi_of_local_secMap C.d₁ (fun U a x hx => C.local_two (B := U) a x hx) }

variable [CompactSpace V] [T2Space V]

theorem one_quotient :
    ∃ δ : (analyticH (V := V) 0).obj C.closedOne →ₗ[ℂ] (analyticH (V := V) 1).obj M,
      Function.Surjective δ ∧
        Function.Exact ((analyticH (V := V) 0).map C.toClosed).hom δ :=
  softModule_connecting C.exact_first (C.soft zeroLaw) 0

theorem two_quotient :
    ∃ δ : (analyticH (V := V) 0).obj (C.smooth twoLaw) →ₗ[ℂ] (analyticH (V := V) 2).obj M,
      Function.Surjective δ ∧
        Function.Exact ((analyticH (V := V) 0).map C.d₁).hom δ := by
  obtain ⟨a,ha,ea⟩ := softModule_connecting C.exact_last (C.soft oneLaw) 0
  obtain ⟨b,hb,eb⟩ := softModule_connecting C.exact_first (C.soft zeroLaw) 1
  have hz := softModule_acyclic (C.soft zeroLaw) 1 (by decide)
  refine ⟨b.comp a,hb.comp ha,?_⟩
  intro x
  change b (a x) = 0 ↔ _
  change Function.Exact ((analyticH (V := V) 0).map C.d₁).hom a at ea
  rw [eb (a x),← ea x]
  constructor
  · rintro ⟨y,hy⟩
    rw [← hy,hz.elim y 0,map_zero]
  · intro h
    exact ⟨0,by rw [h,map_zero]⟩

end LineCover

end QHD.StacksBridge.Analytification
