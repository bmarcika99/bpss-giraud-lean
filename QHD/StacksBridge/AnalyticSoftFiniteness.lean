import QHD.StacksBridge.AnalyticCompactCocycles
import QHD.StacksBridge.AnalyticPointSupport

/-! # Connecting homomorphisms through a soft module

In a soft resolution write J for the last soft module before the
cocycles Z. It suffices to improve global cocycles by a compact linear
operator K such that x − Kx lifts to a global section of J. The lifts
need not be linear or continuous in x.
-/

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

variable {V : TopCat.{0}} [ChartedSpace CPlane V] [CompactSpace V] [T2Space V]
  {F G T : _root_.Modules (holoSpace V)}

abbrev SoftModule (F : _root_.Modules (holoSpace V)) :=
  Stacks.Topology.IsSoft ((_root_.SheafOfModules.toSheaf _).obj F)

theorem softModule_acyclic (h : SoftModule F) (q : ℕ) (hq : 0 < q) :
    Subsingleton ((analyticH (V := V) q).obj F) := by
  have hz := Dolbeault.soft_higher ((_root_.SheafOfModules.toSheaf _).obj F) h q hq
  have hu : IsZero ((forgottenH (holoStructure V) q).obj F) :=
    hz.of_iso ((forgetSectionsIso (holoStructure V) q).app F)
  exact AddCommGrpCat.subsingleton_of_isZero hu

/-- An explicit linear quotient description, including the kernel of
the connecting map, over the complex numbers. -/
theorem softModule_connecting {i : F ⟶ G} {p : G ⟶ T} {w : i ≫ p = 0}
    (hs : (ShortComplex.mk i p w).ShortExact) (hg : SoftModule G) (q : ℕ) :
    ∃ δ : (analyticH (V := V) q).obj T →ₗ[ℂ] (analyticH (V := V) (q+1)).obj F,
      Function.Surjective δ ∧ Function.Exact ((analyticH (V := V) q).map p).hom δ := by
  let L := ComparisonPair.sections (holoSpace V)
  let D := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives L
  let δ := (ModuleCat.restrictScalars (holoScalars V)).map (D.δ hs q)
  have he : Function.Exact δ.hom ((analyticH (V := V) (q+1)).map i).hom :=
    fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_δ₂ hs q)) x
  have hz := softModule_acyclic hg (q+1) (Nat.succ_pos q)
  exact ⟨δ.hom, fun y => (he y).mp (hz.elim _ _),
    fun x => ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (D.exact_δ₁ hs q)) x⟩

end QHD.StacksBridge.Analytification
