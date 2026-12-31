import QHD.StacksBridge.HolomorphicCharts
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.LocallyContractible

/-! # The topology needed for the singular resolution comes from the charts -/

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

theorem surface_locally_contractible (V : Type) [TopologicalSpace V] [ChartedSpace CPlane V] :
    LocallyContractibleSpace V := by
  intro x U hu
  obtain ⟨O, hO, ho, hx⟩ := mem_nhds_iff.mp hu
  let W : Opens V := ⟨O, ho⟩
  obtain ⟨r, D, hr, hd, h, hb, hs⟩ := chart_ball (U := W) (x := x) hx
  let B := Metric.ball (surfaceChart x x) r
  letI : ContractibleSpace B :=
    (convex_ball (surfaceChart x x) r).contractibleSpace ⟨_, Metric.mem_ball_self hr⟩
  have hDU : (D : Set V) ⊆ U := fun _ hy => hO (h hy)
  have f : Continuous (fun y : D => surfaceChart x y.val) :=
    continuousOn_iff_continuous_restrict.mp
      ((surfaceChart x).continuousOn.mono (show (D : Set V) ⊆ (surfaceChart x).source
        from fun y hy => (hs y hy).1))
  have g : Continuous (fun z : B => (surfaceChart x).symm z.val) :=
    continuousOn_iff_continuous_restrict.mp
      ((surfaceChart x).continuousOn_symm.mono (show B ⊆ (surfaceChart x).target
        from fun _ hz => (hb hz).1))
  let a : C(D, B) := ⟨fun y => ⟨surfaceChart x y.val, (hs _ y.property).2⟩,
    f.subtype_mk _⟩
  let b : C(B, U) := ⟨fun z => ⟨(surfaceChart x).symm z.val, hO (hb z.property).2⟩,
    g.subtype_mk _⟩
  have e : ContinuousMap.inclusion hDU = b.comp a := by
    apply ContinuousMap.ext
    intro y
    exact Subtype.ext ((surfaceChart x).left_inv (hs _ y.property).1).symm
  refine ⟨D, hDU, D.isOpen.mem_nhds hd, ?_⟩
  rw [e]
  exact ((id_nullhomotopic B).comp_left a).comp_right b

theorem surface_second_countable (V : Type) [TopologicalSpace V] [ChartedSpace CPlane V]
    [CompactSpace V] : SecondCountableTopology V :=
  ChartedSpace.secondCountable_of_sigmaCompact CPlane V

end QHD.StacksBridge.HodgeComparison
