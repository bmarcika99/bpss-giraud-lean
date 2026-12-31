import QHD.StacksBridge.AnalyticPencilCohomology
import QHD.StacksBridge.SoftResolution
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness

/-! # Higher cohomology and maps invertible off finitely many points -/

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

def SupportedOnFiniteSet (F : _root_.Modules (holoSpace V)) : Prop :=
  ∃ E : Set V, E.Finite ∧ ∀ U : Opens V, Disjoint (U : Set V) E →
    Subsingleton (F.val.obj (op U))

theorem soft_of_finite_support [T2Space V] {F : _root_.Modules (holoSpace V)}
    (h : SupportedOnFiniteSet F) :
    Stacks.Topology.IsSoft ((_root_.SheafOfModules.toSheaf _).obj F) := by
  classical
  obtain ⟨E,hE,empty⟩ := h
  let G : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨F.val.presheaf,F.isSheaf⟩
  intro K _ U hKU a
  let W : Opens V := ⟨(E ∩ (U : Set V))ᶜ,(hE.subset (Set.inter_subset_left : E ∩ (U : Set V) ⊆ E)).isClosed.isOpen_compl⟩
  have cov : U ⊔ W = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    by_cases hx : x ∈ U
    · exact Or.inl hx
    · exact Or.inr (fun h => hx h.2)
  have hz : Subsingleton (G.obj.obj (op (U ⊓ W))) :=
    empty (U ⊓ W) (Set.disjoint_left.mpr fun _ hx he => hx.2 ⟨he,hx.1⟩)
  have glue (T : Opens V) (e : U ⊔ W = T) :
      ∃ b : G.obj.obj (op T),
        G.obj.map (homOfLE (le_sup_left.trans (le_of_eq e))).op b = a := by
    subst T
    let H : TopCat.Sheaf (Type 0) V :=
      ⟨G.obj ⋙ forget AddCommGrpCat.{0},
        (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{0}) _).mp G.property⟩
    let M := (Opens.mayerVietorisSquare U W).sheafCondition_of_sheaf H
    let z : G.obj.obj (op W) := 0
    exact ⟨M.glue a z (hz.elim _ _), M.map_f₂₄_op_glue a z (hz.elim _ _)⟩
  obtain ⟨b,hb⟩ := glue ⊤ cov
  refine ⟨b,U,le_rfl,hKU,?_⟩
  exact hb.trans (Stacks.SheafOfModules.res_id F a).symm

theorem finite_support_acyclic [CompactSpace V] [T2Space V] {F : _root_.Modules (holoSpace V)}
    (h : SupportedOnFiniteSet F) (q : ℕ) (hq : 0 < q) :
    Subsingleton ((analyticH (V := V) q).obj F) := by
  have hz := Dolbeault.soft_higher ((_root_.SheafOfModules.toSheaf _).obj F)
    (soft_of_finite_support h) q hq
  have hu : IsZero ((forgottenH (holoStructure V) q).obj F) :=
    hz.of_iso ((forgetSectionsIso (holoStructure V) q).app F)
  exact AddCommGrpCat.subsingleton_of_isZero hu

abbrev analyticStalk (x : V) :=
  AlgebraicGeometry.SheafOfModules.stalkFunctor (X := V) (ringCatSheaf (holoSpace V)) x

variable {F G : _root_.Modules (holoSpace V)}

def IsoOffFinite (i : F ⟶ G) : Prop :=
  ∃ E : Set V, E.Finite ∧ ∀ x : V, x ∉ E → IsIso ((analyticStalk x).map i)

theorem supported_of_stalk_zero (E : Set V) (hE : E.Finite)
    (h : ∀ x : V, x ∉ E → IsZero ((analyticStalk x).obj F)) :
    SupportedOnFiniteSet F := by
  refine ⟨E,hE,fun U hU => ⟨fun s t => ?_⟩⟩
  let A : TopCat.Sheaf AddCommGrpCat.{0} V := ⟨F.val.presheaf,F.isSheaf⟩
  refine TopCat.Presheaf.section_ext A U s t ?_
  intro x hx
  have hn : x ∉ E := fun he => Set.disjoint_left.mp hU hx he
  exact (ModuleCat.subsingleton_of_isZero (h x hn)).elim _ _

theorem onto_of_source_acyclic {T : _root_.Modules (holoSpace V)}
    {i : F ⟶ G} {p : G ⟶ T} {w : i ≫ p = 0}
    (hs : (ShortComplex.mk i p w).ShortExact) (q : ℕ)
    (hf : Subsingleton ((analyticH (V := V) (q+1)).obj F)) :
    Function.Surjective ((analyticH (V := V) q).map p).hom := by
  let L := ComparisonPair.sections (holoSpace V)
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  let H := analyticH (V := V) q
  let δ := (ModuleCat.restrictScalars (holoScalars V)).map (D.δ hs q)
  have he : Function.Exact (H.map p).hom δ.hom :=
    fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_δ₁ hs q)) x
  exact fun x => (he x).mp (hf.elim _ _)

/-- The map need only be invertible on stalks outside a finite set.
In particular, the second section need not act injectively at the
exceptional points of a nonreduced divisor. -/
theorem onto_of_isoOffFinite [CompactSpace V] [T2Space V] {g : F ⟶ G} (h : IsoOffFinite g) (q : ℕ) (hq : 0 < q) :
    Function.Surjective ((analyticH (V := V) q).map g).hom := by
  obtain ⟨E,hE,good⟩ := h
  let a := Abelian.factorThruImage g
  let b := Abelian.image.ι g
  have e : a ≫ b = g := Abelian.image.fac g
  have ha : (ShortComplex.kernelSequence a).ShortExact :=
    { exact := ShortComplex.kernelSequence_exact a, epi_g := inferInstanceAs (Epi a) }
  have hb : (ShortComplex.cokernelSequence b).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact b, mono_f := inferInstanceAs (CategoryTheory.Mono b) }
  have both (x : V) (hx : x ∉ E) :
      IsZero ((analyticStalk x).obj (kernel a)) ∧ IsZero ((analyticStalk x).obj (cokernel b)) := by
    let L := analyticStalk x
    have e' : L.map a ≫ L.map b = L.map g := (L.map_comp a b).symm.trans (congrArg L.map e)
    letI : IsIso (L.map g) := good x hx
    letI : CategoryTheory.Mono (L.map a) := mono_of_mono_fac e'
    letI : Epi (L.map b) := epi_of_epi_fac e'
    have h₁ := (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
      (X := V) (ShortComplex.kernelSequence a)).mp ha x
    have h₂ := (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
      (X := V) (ShortComplex.cokernelSequence b)).mp hb x
    letI : Epi (L.map a) := h₁.epi_g
    letI : CategoryTheory.Mono (L.map b) := h₂.mono_f
    exact ⟨h₁.isIso_g_iff.mp (isIso_of_mono_of_epi (L.map a)),
      h₂.isIso_f_iff.mp (isIso_of_mono_of_epi (L.map b))⟩
  have hk : SupportedOnFiniteSet (kernel a) :=
    supported_of_stalk_zero E hE (fun x hx => (both x hx).1)
  have hc : SupportedOnFiniteSet (cokernel b) :=
    supported_of_stalk_zero E hE (fun x hx => (both x hx).2)
  have sa := onto_of_source_acyclic (V := V) (i := kernel.ι a) (p := a) ha q
    (finite_support_acyclic hk (q+1) (Nat.succ_pos q))
  have sb := onto_of_quotient_vanish (V := V) (i := b) (p := cokernel.π b) hb q
    (finite_support_acyclic hc q hq)
  rw [← e, Functor.map_comp]
  exact sb.comp sa

end QHD.StacksBridge.Analytification
