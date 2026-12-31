import QHD.StacksBridge.AnalyticChartBounds

/-! # Bounded line-valued solutions on a smaller chart -/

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
variable {T : Type} [TopologicalSpace T]
variable {X : Type} [AddCommGroup X] [Module ℂ X] {P : X → Prop}

namespace Disc

open Metric

variable {C} (G : C.Disc B)

def chartRead (R : SmoothLaw E) :
    C.sectionModule R B →ₗ[ℂ] (CPlane → E) where
  toFun a := readSmooth R (C.onFrame (R := R) G.frame a).val G.center
  map_add' a b := by
    have e : C.onFrame (R := R) G.frame (a+b) =
        C.onFrame (R := R) G.frame a + C.onFrame (R := R) G.frame b :=
      Subtype.ext (funext fun _ => smul_add _ _ _)
    rw [e]
    exact readSmooth_add R _ _ _
  map_smul' c a := by
    have e : C.onFrame (R := R) G.frame (c • a) = c • C.onFrame (R := R) G.frame a := by
      apply Subtype.ext
      funext y
      exact smul_comm ((C.changeOfFrame G.center y.val).val ⟨y.val,C.mem y.val,G.frame y.property⟩)
        c ((show C.sections R B from a).val y)
    rw [e]
    exact readSmooth_smul R _ _ _

theorem chartRead_at (a : C.sectionModule R B) {y : V} (hy : y ∈ B) :
    G.chartRead R a (surfaceChart G.center y) =
      C.view R G.center y hy (G.frame hy) a :=
  readSmooth_at R _ (G.chart y hy) hy

theorem chartRead_reg (a : C.sectionModule R B) (w : CPlane) (hw : w ∈ G.domain) :
    ContDiffAt ℝ ∞ (G.chartRead R a) w :=
  (readSmooth_smooth R (C.onFrame (R := R) G.frame a) G.center).contDiffAt
    (G.domain_open.mem_nhds hw)

theorem chartRead_bound {a : X → C.sectionModule R B} (h : G.Bound P a) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ x, P x → ∀ w ∈ G.domain, ‖G.chartRead R (a x) w‖ ≤ N := by
  obtain ⟨N,hN,he⟩ := h
  refine ⟨N,hN,fun x hx w hw => ?_⟩
  let y := (surfaceChart G.center).symm w
  have e : surfaceChart G.center y = w := (surfaceChart G.center).right_inv hw.1
  rw [← e,G.chartRead_at _ (show y ∈ B from hw.2)]
  exact he x hx y hw.2

def chartWrite (R : SmoothLaw E) (g : X →ₗ[ℂ] (CPlane → E))
    (h : ∀ x, ContDiff ℝ ∞ (g x)) : X →ₗ[ℂ] C.sectionModule R B := by
  let b (x : X) := C.inFrame G.frame
    (smoothFromChart R G.center B (g x) G.chart (fun _ _ => (h x).contDiffAt))
  have ev (x : X) (y : B) : (b x).val y = C.fromPoint R G.center y.val (G.frame y.property)
      (g x (surfaceChart G.center y.val)) := rfl
  refine { toFun := b, map_add' := ?_, map_smul' := ?_ }
  · intro x u
    change b (x+u) = b x + b u
    apply Subtype.ext
    funext y
    change (b (x+u)).val y = (b x).val y + (b u).val y
    rw [ev,ev,ev,map_add,Pi.add_apply,map_add]
  · intro c x
    change b (c • x) = (algebraMap ℂ (↥(holoRing B)) c) • b x
    apply Subtype.ext
    funext y
    change (b (c • x)).val y = c • (b x).val y
    rw [ev,ev,map_smul,Pi.smul_apply,map_smul]

theorem chartWrite_at (g : X →ₗ[ℂ] (CPlane → E)) (h : ∀ x, ContDiff ℝ ∞ (g x))
    (x : X) (y : V) (hy : y ∈ B) :
    C.view R G.center y hy (G.frame hy) (G.chartWrite R g h x) =
      g x (surfaceChart G.center y) :=
  C.point_right R (G.frame hy) (G.chart y hy) _

def Solved {d : SmoothOperator R S} (h : Compatible d) (P : X → Prop)
    (a : X →ₗ[ℂ] C.sectionModule S B) (y : V) : Prop :=
  ∃ (A : Opens V) (k : A ≤ B) (g : X →ₗ[ℂ] C.sectionModule R A), y ∈ A ∧
    (G.shrink k).Bound P g ∧
    ∀ x, C.derivative h A (g x) = C.restrict S k (a x)

theorem solve_chart {d : SmoothOperator R S} (h : Compatible d)
    {a : X →ₗ[ℂ] C.sectionModule S B} {y : V} (hy : y ∈ B)
    {s N : ℝ} (g : X →ₗ[ℂ] (CPlane → E)) (hs : 0 < s)
    (hg : ∀ x, ContDiff ℝ ∞ (g x))
    (hd : ∀ x, ∀ w ∈ ball (surfaceChart G.center y) s, d.run (g x) w = G.chartRead S (a x) w)
    (hn : ∀ x, P x → ∀ w, ‖g x w‖ ≤ N) : G.Solved h P a y := by
  let i := G.center
  let W : Opens V := ⟨(surfaceChart i).source ∩
    surfaceChart i ⁻¹' ball (surfaceChart i y) s,(surfaceChart i).isOpen_inter_preimage isOpen_ball⟩
  let A := B ⊓ W
  have k : A ≤ B := inf_le_left
  let H := G.shrink k
  refine ⟨A,k,H.chartWrite R g hg,
    ⟨hy,G.chart y hy,Set.mem_preimage.mpr (mem_ball_self hs)⟩,?_,?_⟩
  · refine ⟨max 0 N,le_max_left _ _,fun x hx v hv => ?_⟩
    rw [H.chartWrite_at]
    exact (hn x hx _).trans (le_max_right _ _)
  · intro x
    let b := C.onFrame (R := S) G.frame (a x)
    let t := smoothFromChart R i A (g x) H.chart (fun _ _ => (hg x).contDiffAt)
    have e : smoothDifferential d A t = restrictSmooth S k b := by
      apply smooth_ext_chart S _ _ H.chart
      intro v hv
      have hw := H.chart v hv
      have hr := readSmooth_congr S (restrictSmooth S k b).val b.val k (fun _ _ => rfl) hw hv
      exact (smoothDifferential_read d t hw hv).trans
        ((d.germ (smoothFromChart_read R (g x) H.chart (fun _ _ => (hg x).contDiffAt) hv)).trans
          ((hd x _ hv.2.2).trans hr.self_of_nhds.symm))
    apply C.onFrame_injective S H.frame
    change C.onFrame H.frame (C.diff h A (C.inFrame H.frame t)) =
      C.onFrame H.frame (C.restrictLine S k (a x))
    rw [C.diff_frame,C.on_inFrame]
    exact e

theorem solve_one (a : X →ₗ[ℂ] C.sectionModule oneLaw B)
    (closed : ∀ x, C.derivative last_compatible B (a x) = 0)
    (h : G.Bound P a) (y : V) (hy : y ∈ B) :
    G.Solved first_compatible P a y := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (G.domain_open.mem_nhds (chartDomain_mem (G.chart y hy) hy))
  obtain ⟨N,hN,hb⟩ := G.chartRead_bound h
  have hc (x : X) : smoothDifferential (lastOp function_regular) B
      (C.onFrame (R := oneLaw) G.frame (a x)) = 0 := by
    have he : C.diff last_compatible B (a x) = 0 := closed x
    rw [← C.diff_frame last_compatible,he,C.onFrame_zero]
  obtain ⟨s,M,g,hs,_,hg,hd,hn⟩ := solve_ball_one (z := surfaceChart G.center y) (P := P) ((G.chartRead oneLaw).comp a) hr
    (fun x w hw => G.chartRead_reg (a x) w (hsub hw))
    (fun x w hw => smooth_chart_closed (lastOp function_regular) (hc x) G.center w (hsub hw))
    hN (fun x hx w hw => hb x hx w (hsub hw))
  exact G.solve_chart first_compatible hy g hs hg hd hn

theorem solve_two (a : X →ₗ[ℂ] C.sectionModule twoLaw B)
    (h : G.Bound P a) (y : V) (hy : y ∈ B) :
    G.Solved last_compatible P a y := by
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (G.domain_open.mem_nhds (chartDomain_mem (G.chart y hy) hy))
  obtain ⟨N,hN,hb⟩ := G.chartRead_bound h
  obtain ⟨s,M,g,hs,_,hg,hd,hn⟩ := solve_ball_two (z := surfaceChart G.center y) (P := P) ((G.chartRead twoLaw).comp a) hr
    (fun x w hw => G.chartRead_reg (a x) w (hsub hw))
    hN (fun x hx w hw => hb x hx w (hsub hw))
  exact G.solve_chart last_compatible hy g hs hg hd hn

end Disc

end LineCover

end QHD.StacksBridge.Analytification
