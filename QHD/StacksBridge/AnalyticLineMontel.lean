import QHD.StacksBridge.AnalyticLineContinuity
import QHD.StacksBridge.AnalyticNormalFamilies

/-! # Compact families of holomorphic coefficients in a line chart -/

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
    {M : _root_.Modules (holoSpace V)} {A B : Opens V}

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
variable {T : Type} [TopologicalSpace T]

theorem chart_evaluation {s : Set CPlane} (hs : IsOpen s) {m : ℝ}
    (v : T → ↥(chartFamily s m)) (hv : Continuous v)
    (z : T → CPlane) (hz : Continuous z) (h : ∀ t, z t ∈ s) :
    Continuous (fun t => readChart (v t).val (z t)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds (h t))
  have hl := UniformOnFun.tendsto_iff_tendstoUniformlyOn.mp
    ((continuous_subtype_val.comp hv).tendsto t) (Metric.closedBall (z t) r)
    ⟨isCompact_closedBall _ _,hsub⟩
  let f := readChart (v t).val
  have hc : ContinuousAt (fun u => f (z u)) t :=
    ((v t).property.1.continuousOn.continuousAt (hs.mem_nhds (h t))).comp hz.continuousAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp := half_pos hε
  filter_upwards [hl _ (Metric.dist_mem_uniformity hp),
    (hz.continuousAt (x := t)).preimage_mem_nhds (Metric.closedBall_mem_nhds _ hr),
    Metric.tendsto_nhds.mp hc.tendsto (ε / 2) hp] with u hu hk he
  have e : dist (f (z u)) (readChart (v u).val (z u)) < ε / 2 := hu (z u) hk
  have e' : dist (readChart (v u).val (z u)) (f (z u)) < ε / 2 := by rw [dist_comm]; exact e
  exact (dist_triangle _ (f (z u)) _).trans_lt ((add_lt_add e' he).trans_eq (add_halves ε))

structure Disc (C : LineCover M) (B : Opens V) where
  center : V
  frame : B ≤ C.dom center
  chart : ∀ y ∈ B, y ∈ (surfaceChart center).source

namespace Disc

variable {C} (D : C.Disc B)

def shrink (k : A ≤ B) : C.Disc A :=
  ⟨D.center,k.trans D.frame,fun y hy => D.chart y (k hy)⟩

abbrev domain : Set CPlane := chartDomain D.center B

theorem domain_open : IsOpen D.domain := chartDomain_open _ _

abbrev coordinates (a : C.sectionModule zeroLaw B) :=
  C.onFrame (R := zeroLaw) D.frame a

def Bounded (a : C.sectionModule zeroLaw B) (m : ℝ) : Prop :=
  ∀ y : B, ‖(D.coordinates a).val y‖ ≤ m

abbrev Parameters (m : ℝ) := ↥(chartFamily D.domain m)

theorem compact_parameters (m : ℝ) : CompactSpace (D.Parameters m) :=
  isCompact_iff_compactSpace.mp (chartFamily_compact D.domain_open)

def coefficient {m : ℝ} (t : D.Parameters m) : holoRing B :=
  fromChart functionLaw D.center B (readChart t.val) D.chart
    (fun y hy => t.property.1.contDiffAt
      (D.domain_open.mem_nhds (chartDomain_mem (D.chart y hy) hy)))

theorem coefficient_continuous {m : ℝ} (v : T → D.Parameters m) (hv : Continuous v) :
    Continuous (fun z : T × ↥B => (D.coefficient (v z.1)).val z.2) := by
  have h : Continuous (fun y : B => surfaceChart D.center y.val) :=
    continuousOn_iff_continuous_restrict.mp ((surfaceChart D.center).continuousOn.mono
      (show (B : Set V) ⊆ (surfaceChart D.center).source from fun _ hy => D.chart _ hy))
  exact chart_evaluation D.domain_open (fun z : T × ↥B => v z.1) (hv.comp continuous_fst)
    (fun z => surfaceChart D.center z.2.val) (h.comp continuous_snd)
    (fun z => chartDomain_mem (D.chart z.2.val z.2.property) z.2.property)

def unitSection : C.sectionModule zeroLaw B :=
  C.includeSection B (C.basisEquiv D.frame 1)

def realize {m : ℝ} (t : D.Parameters m) : C.sectionModule zeroLaw B :=
  C.scale zeroLaw B (D.coefficient t) D.unitSection

theorem realized_family {m : ℝ} (v : T → D.Parameters m) (hv : Continuous v) :
    C.LocalFamily zeroLaw B (fun t => D.realize (v t)) :=
  C.family_of_generated (Generated.basic (fun t => D.coefficient (v t))
    D.unitSection (D.coefficient_continuous v hv))

theorem realizes {a : C.sectionModule zeroLaw B} {m : ℝ}
    (ha : C.derivative first_compatible B a = 0) (hm : D.Bounded a m) :
    ∃ t : D.Parameters m, D.realize t = a := by
  have hc : smoothDifferential (firstOp function_regular) B (D.coordinates a) = 0 := by
    change C.diff first_compatible B a = 0 at ha
    unfold coordinates
    rw [← C.diff_frame first_compatible,ha,C.onFrame_zero]
  let g : formModule functionLaw B :=
    ⟨(D.coordinates a).val,closed_holomorphic function_regular _ hc⟩
  let f := readForm functionLaw g.val D.center
  have hnorm (z : CPlane) (hz : z ∈ D.domain) : ‖f z‖ ≤ m := by
    let y : B := ⟨(surfaceChart D.center).symm z,hz.2⟩
    have e : surfaceChart D.center y.val = z :=
      (surfaceChart D.center).right_inv hz.1
    have he := readForm_at functionLaw g.val (D.chart y.val y.property) y.property
    rw [e] at he
    exact (congrArg norm he).le.trans (hm y)
  let t : D.Parameters m :=
    ⟨UniformOnFun.ofFun (chartCompacta D.domain) f,readForm_smooth functionLaw g D.center,hnorm⟩
  have ec : (D.coefficient t).val = (D.coordinates a).val :=
    funext fun y => readForm_at functionLaw g.val (D.chart y.val y.property) y.property
  have eu : C.onFrame D.frame (R := zeroLaw) D.unitSection =
      inclusion V function_regular B (1 : holoRing B) := by
    unfold unitSection
    rw [C.include_onFrame,LinearEquiv.symm_apply_apply]
  refine ⟨t,C.onFrame_injective zeroLaw D.frame ?_⟩
  apply Subtype.ext
  funext y
  let c := (C.changeOfFrame D.center y.val).val ⟨y.val,C.mem y.val,D.frame y.property⟩
  let u := (show C.sections zeroLaw B from D.unitSection).val y
  have e : c * u = 1 := congrArg (fun b : smoothModule zeroLaw B => b.val y) eu
  change c * ((D.coefficient t).val y * u) = (D.coordinates a).val y
  rw [mul_left_comm,e,mul_one,ec]

end Disc

end LineCover

end QHD.StacksBridge.Analytification
