import QHD.StacksBridge.HolomorphicDifferential
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.Compact

/-! # Holomorphic functions on a compact connected surface

Apply the maximum modulus principle in one chart at each point of
the maximum level set. The fibre of the value at a maximum is clopen.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open Set Filter TopologicalSpace IsManifold
open scoped Topology ContDiff Manifold

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  (a : formModule functionLaw (⊤ : Opens V))

def holoValue (x : V) : ℂ := a.val ⟨x, trivial⟩

theorem holoValue_read (i : V) (z : CPlane) :
    readForm functionLaw a.val i z = holoValue a ((surfaceChart i).symm z) := by
  have h : (surfaceChart i).symm z ∈ (⊤ : Opens V) := trivial
  simp only [readForm, dif_pos h] <;> rfl

theorem holoValue_near (x : V) :
    holoValue a =ᶠ[𝓝 x] (readForm functionLaw a.val x ∘ surfaceChart x) := by
  filter_upwards [(surfaceChart x).open_source.mem_nhds (mem_chart_source CPlane x)] with y hy
  exact (readForm_at functionLaw a.val hy (show y ∈ (⊤ : Opens V) from trivial)).symm

theorem holoValue_continuous : Continuous (holoValue a) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hx := mem_chart_source CPlane x
  have hc : ContinuousAt (surfaceChart x) x :=
    (surfaceChart x).continuousOn.continuousAt ((surfaceChart x).open_source.mem_nhds hx)
  exact ((a.property x x trivial hx).continuousAt.comp hc).congr (holoValue_near a x).symm

theorem holoValue_local (x : V) (hm : ∀ y, ‖holoValue a y‖ ≤ ‖holoValue a x‖) :
    ∀ᶠ y in 𝓝 x, holoValue a y = holoValue a x := by
  let f := readForm functionLaw a.val x
  let z := surfaceChart x x
  have hx := mem_chart_source CPlane x
  have ht : x ∈ (⊤ : Opens V) := trivial
  have hf : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ f w := by
    filter_upwards [chartDomain_near hx ht] with w hw
    exact ((readForm_smooth functionLaw a x).contDiffAt
      ((chartDomain_open x ⊤).mem_nhds hw)).differentiableAt (by simp)
  have he : f z = holoValue a x := readForm_self functionLaw a.val ht
  have hmax : IsLocalMax (norm ∘ f) z := by
    refine Filter.Eventually.of_forall fun w => ?_
    change ‖readForm functionLaw a.val x w‖ ≤ ‖f z‖
    rw [he, holoValue_read]
    exact hm _
  have hc : ContinuousAt (surfaceChart x) x :=
    (surfaceChart x).continuousOn.continuousAt ((surfaceChart x).open_source.mem_nhds hx)
  have h := Complex.eventually_eq_of_isLocalMax_norm hf hmax
  have hc' : Tendsto (surfaceChart x) (𝓝 x) (𝓝 z) := hc
  filter_upwards [hc'.eventually h, holoValue_near a x] with y hy hg
  exact hg.trans (hy.trans he)

variable (V) [CompactSpace V] [ConnectedSpace V]

theorem holoConstant_bijective :
    Function.Bijective (holoConstant (⊤ : Opens V)) := by
  constructor
  · intro c d h
    obtain ⟨x⟩ := (inferInstance : Nonempty V)
    exact congrArg (fun b : formModule functionLaw (⊤ : Opens V) => holoValue b x) h
  · intro b
    obtain ⟨c, _, hc⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      (holoValue_continuous b).norm.continuousOn
    let S := {x : V | holoValue b x = holoValue b c}
    have hs : IsClopen S := by
      refine ⟨isClosed_eq (holoValue_continuous b) continuous_const, isOpen_iff_mem_nhds.mpr ?_⟩
      intro x hx
      change holoValue b x = holoValue b c at hx
      have hm (y : V) : ‖holoValue b y‖ ≤ ‖holoValue b x‖ := by
        rw [hx]
        exact hc (mem_univ y)
      filter_upwards [holoValue_local b x hm] with y hy
      exact hy.trans hx
    have hu := hs.eq_univ ⟨c, rfl⟩
    refine ⟨holoValue b c, Subtype.ext ?_⟩
    funext y
    have h : y.val ∈ S := by rw [hu]; trivial
    exact (show holoValue b y.val = holoValue b c from h).symm

def holoConstantsEquiv : ℂ ≃ₗ[ℂ] formModule functionLaw (⊤ : Opens V) :=
  LinearEquiv.ofBijective _ (holoConstant_bijective V)

end QHD.StacksBridge.HodgeComparison
