import QHD.StacksBridge.HolomorphicLaws
import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # Coordinate changes on a complex surface

The chart at each point provides a frame for storing the value of a
form there. On a neighbourhood we work in one fixed chart.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open Set Filter
open scoped Topology ContDiff
open TopologicalSpace IsManifold
open scoped Manifold

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]

abbrev surfaceChart (i : V) := chartAt CPlane i

def rechart (i j : V) : CPlane → CPlane :=
  surfaceChart j ∘ (surfaceChart i).symm

def chartJac (i j x : V) : PlaneEnd :=
  fderiv ℂ (rechart i j) (surfaceChart i x)

def chartDomain (i : V) (U : Opens V) : Set CPlane :=
  (surfaceChart i).target ∩ (surfaceChart i).symm ⁻¹' (U : Set V)

theorem chartDomain_open (i : V) (U : Opens V) : IsOpen (chartDomain i U) :=
  (surfaceChart i).isOpen_inter_preimage_symm U.isOpen

variable {i j k x : V} {U : Opens V}

theorem chartDomain_mem (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    surfaceChart i x ∈ chartDomain i U :=
  ⟨(surfaceChart i).map_source hi, show (surfaceChart i).symm (surfaceChart i x) ∈ U by
    rwa [(surfaceChart i).left_inv hi]⟩

theorem chartDomain_near (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    chartDomain i U ∈ 𝓝 (surfaceChart i x) :=
  (chartDomain_open i U).mem_nhds (chartDomain_mem hi hx)

theorem rechart_apply (j : V) (hi : x ∈ (surfaceChart i).source) :
    rechart i j (surfaceChart i x) = surfaceChart j x := by
  exact congrArg (surfaceChart j) ((surfaceChart i).left_inv hi)

theorem chartJac_self (hi : x ∈ (surfaceChart i).source) :
    chartJac i i x = ContinuousLinearMap.id ℂ CPlane := by
  have he : rechart i i =ᶠ[𝓝 (surfaceChart i x)] id := by
    filter_upwards [(surfaceChart i).open_target.mem_nhds
      ((surfaceChart i).map_source hi)] with z hz
    exact (surfaceChart i).right_inv hz
  unfold chartJac
  rw [he.fderiv_eq (𝕜 := ℂ), fderiv_id]

/-- Shrink inside any prescribed open to the inverse image of a ball
in a single chart. -/
theorem chart_ball {x : V} (hx : x ∈ U) :
    ∃ (r : ℝ) (D : Opens V), 0 < r ∧ x ∈ D ∧ D ≤ U ∧
      Metric.ball (surfaceChart x x) r ⊆ chartDomain x U ∧
      ∀ y ∈ D, y ∈ (surfaceChart x).source ∧
        surfaceChart x y ∈ Metric.ball (surfaceChart x x) r := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (chartDomain_near (mem_chart_source CPlane x) hx)
  let D : Opens V := ⟨(surfaceChart x).source ∩
    surfaceChart x ⁻¹' Metric.ball (surfaceChart x x) r,
    (surfaceChart x).isOpen_inter_preimage Metric.isOpen_ball⟩
  refine ⟨r, D, hr, ?_, ?_, h, fun _ hy => hy⟩
  · change x ∈ (surfaceChart x).source ∩
      surfaceChart x ⁻¹' Metric.ball (surfaceChart x x) r
    refine ⟨mem_chart_source CPlane x, ?_⟩
    change surfaceChart x x ∈ Metric.ball (surfaceChart x x) r
    exact Metric.mem_ball_self hr
  · intro y hy
    have e : (surfaceChart x).symm (surfaceChart x y) ∈ U := (h hy.2).2
    rwa [(surfaceChart x).left_inv hy.1] at e

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem rechart_smooth (hi : x ∈ (surfaceChart i).source)
    (hj : x ∈ (surfaceChart j).source) :
    ContDiffAt ℂ ∞ (rechart i j) (surfaceChart i x) := by
  have h := IsManifold.compatible_of_mem_maximalAtlas (I := 𝓘(ℂ, CPlane)) (n := ∞)
    (chart_mem_maximalAtlas i) (chart_mem_maximalAtlas j)
  let W : Opens V := ⟨(surfaceChart j).source, (surfaceChart j).open_source⟩
  have he : ContDiffOn ℂ ∞ (rechart i j)
      (chartDomain i W ∩ range (id : CPlane → CPlane)) := h.1
  rw [range_id, inter_univ] at he
  exact he.contDiffAt (chartDomain_near hi (U := W) hj)

theorem chartJac_comp (hi : x ∈ (surfaceChart i).source)
    (hj : x ∈ (surfaceChart j).source) (hk : x ∈ (surfaceChart k).source) :
    (chartJac j k x).comp (chartJac i j x) = chartJac i k x := by
  have he : rechart j k ∘ rechart i j =ᶠ[𝓝 (surfaceChart i x)] rechart i k := by
    let W : Opens V := ⟨(surfaceChart j).source, (surfaceChart j).open_source⟩
    filter_upwards [chartDomain_near hi (U := W) hj] with z hz
    exact rechart_apply k (i := j) (x := (surfaceChart i).symm z) hz.2
  have dj : DifferentiableAt ℂ (rechart j k) (rechart i j (surfaceChart i x)) := by
    rw [rechart_apply j hi]
    exact (rechart_smooth hj hk).differentiableAt (by simp)
  have e := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ dj ((rechart_smooth hi hj).differentiableAt (by simp)),
    rechart_apply j hi] at e
  exact e

end QHD.StacksBridge.HodgeComparison
