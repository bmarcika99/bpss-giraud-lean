import QHD.StacksBridge.AnalyticAffineGerms
import QHD.StacksBridge.HolomorphicCharts

/-! # A surface atlas from local projections of affine zero loci

A chart uses two regular functions. To check the inverse it suffices to
check its finitely many ambient coordinates on one affine neighbourhood.
The compatibility of the charts is a consequence of these two facts.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology ContDiff Manifold

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 330000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S}
  {e e' : OpenPartialHomeomorph (Point p b) CPlane} {x : Point p b}

theorem inverse_tendsto (hx : x ∈ e.source) :
    Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
  have h : ContinuousAt e.symm (e x) :=
    e.symm.continuousOn.continuousAt (e.open_target.mem_nhds (e.map_source hx))
  have t := h.tendsto
  rw [e.left_inv hx] at t
  exact t

def IsSurfaceChart (e : OpenPartialHomeomorph (Point p b) CPlane) : Prop :=
  ∀ x ∈ e.source,
    (∃ u v : Parameter x, ∀ᶠ y in 𝓝 x, e y = (readParameter u y, readParameter v y)) ∧
    ∀ t : Parameter x, ContDiffAt ℂ ∞ (readParameter t ∘ e.symm) (e x)

/-- A projection to two of the ambient coordinates with a holomorphic
graph as inverse supplies a surface chart. -/
theorem surfaceChart_of_projection {ι : Type} [Fintype ι] {U : X.Opens}
    (hU : IsAffineOpen U) (a : ι → Γ(X,U)) (onto : Function.Surjective (presentation p a))
    (i j : ι) (h : ∀ x ∈ e.source, center x ∈ U)
    (proj : ∀ x (hx : x ∈ e.source),
      e x = (value x.hom (h x hx) (a i), value x.hom (h x hx) (a j)))
    (graph : ∀ x (hx : x ∈ e.source),
      ContDiffAt ℂ ∞ (localCoordinates (h x hx) a ∘ e.symm) (e x)) :
    IsSurfaceChart e := by
  intro x hx
  constructor
  · let t : ι → Parameter x := fun k => ⟨⟨U, h x hx⟩, a k⟩
    refine ⟨t i, t j, ?_⟩
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [readParameter_eq (t i) y (h y hy), readParameter_eq (t j) y (h y hy)]
    exact proj y hy
  · intro t
    obtain ⟨G, hG, he⟩ := parameter_in_chart (h x hx) a hU onto t
    have hg : ContDiffAt ℂ ∞ G ((localCoordinates (h x hx) a ∘ e.symm) (e x)) := by
      rw [Function.comp_apply, e.left_inv hx]
      exact hG
    exact (hg.comp _ (graph x hx)).congr_of_eventuallyEq ((inverse_tendsto hx).eventually he)

theorem transition_smooth (he : IsSurfaceChart e) (he' : IsSurfaceChart e')
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    ContDiffAt ℂ ∞ (e' ∘ e.symm) (e x) := by
  obtain ⟨u, v, huv⟩ := (he' x hx').1
  have h := (he x hx).2
  exact ((h u).prodMk (h v)).congr_of_eventuallyEq ((inverse_tendsto hx).eventually huv)

variable (cov : ∀ x : Point p b, ∃ e : OpenPartialHomeomorph (Point p b) CPlane,
  x ∈ e.source ∧ IsSurfaceChart e)

def surfaceAtlas : ChartedSpace CPlane (Point p b) where
  atlas := {e | IsSurfaceChart e}
  chartAt x := (cov x).choose
  mem_chart_source x := (cov x).choose_spec.1
  chart_mem_atlas x := (cov x).choose_spec.2

theorem surfaceAtlas_chart (x : Point p b) :
    letI := surfaceAtlas cov
    IsSurfaceChart (surfaceChart x) :=
  (cov x).choose_spec.2

theorem surfaceAtlas_manifold :
    letI := surfaceAtlas cov
    IsManifold 𝓘(ℂ, CPlane) ∞ (Point p b) := by
  letI := surfaceAtlas cov
  apply isManifold_of_contDiffOn
  intro e e' he he' z hz
  have hz' : z ∈ e.target ∧ e.symm z ∈ e'.source := hz.1
  have h := transition_smooth (e := e) (e' := e') he he' (e.map_target hz'.1) hz'.2
  rw [e.right_inv hz'.1] at h
  exact h.contDiffWithinAt

end QHD.StacksBridge.Analytification
