import QHD.StacksBridge.HolomorphicDifferential
import QHD.StacksBridge.HolomorphicPrimitives

/-! # Local primitives are actual sections on smaller opens -/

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
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {U D : Opens V} {i j x : V}

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]
variable {R : FormLaw E} {S : FormLaw F}

theorem chart_closed (d : FormOperator R S) {a : formModule R U}
    (h : formDifferential d U a = 0) (i : V) :
    ∀ z ∈ chartDomain i U, d.run (readForm R a.val i) z = 0 := by
  intro z hz
  have e := differential_read d a (i := i) (x := (surfaceChart i).symm z)
    ((surfaceChart i).map_target hz.1) hz.2
  change readForm S (formDifferential d U a).val i _ = _ at e
  rw [(surfaceChart i).right_inv hz.1, h] at e
  exact e.symm.trans (congrFun (readForm_zero S U i) z)

theorem lift_chart_primitive (d : FormOperator R S) (a : formModule S U)
    (h : D ≤ U) (hD : ∀ y ∈ D, y ∈ (surfaceChart i).source)
    (f : CPlane → E) (hf : ∀ y ∈ D, ContDiffAt ℂ ∞ f (surfaceChart i y))
    (he : ∀ y ∈ D, d.run f (surfaceChart i y) = readForm S a.val i (surfaceChart i y)) :
    ∃ b : formModule R D, formDifferential d D b = restrictForm S h a := by
  let b := fromChart R i D f hD hf
  refine ⟨b, form_ext_chart S _ _ hD ?_⟩
  intro y hy
  have hs := hD y hy
  have e := readForm_congr S (restrictForm S h a).val a.val h (fun _ _ => rfl) hs hy
  exact (differential_read d b hs hy).trans
    ((d.germ (fromChart_read R f hD hf hy)).trans ((he y hy).trans e.self_of_nhds.symm))

theorem holo_locally_constant (hx : x ∈ U) (a : formModule functionLaw U) (ha : holoGrad U a = 0) :
    ∃ (D : Opens V) (h : D ≤ U), x ∈ D ∧
      ∃ c : ℂ, holoConstant D c = restrictForm functionLaw h a := by
  obtain ⟨r, D, hr, hd, h, hb, hs⟩ := chart_ball hx
  let f := readForm functionLaw a.val x
  have hf := (readForm_smooth functionLaw a x).mono hb
  have e := holo_constant_ball hr hf (fun z hz => chart_closed gradientOp ha x z (hb hz))
  refine ⟨D, h, hd, f (surfaceChart x x), ?_⟩
  apply Subtype.ext
  funext y
  have hy := hs y.val y.property
  exact (e _ hy.2).symm.trans (readForm_at functionLaw a.val hy.1 (h y.property))

theorem holo_locally_exact_one (hx : x ∈ U) (a : formModule covectorLaw U)
    (ha : holoCurl U a = 0) :
    ∃ (D : Opens V) (h : D ≤ U), x ∈ D ∧
      ∃ b : formModule functionLaw D, holoGrad D b = restrictForm covectorLaw h a := by
  obtain ⟨r, D, hr, hd, h, hb, hs⟩ := chart_ball hx
  have hf := (readForm_smooth covectorLaw a x).mono hb
  obtain ⟨f, ho, he⟩ := holo_one_ball hf (fun z hz => chart_closed curlOp ha x z (hb hz))
  refine ⟨D, h, hd, lift_chart_primitive gradientOp a (i := x) h (fun y hy => (hs y hy).1)
    f (fun y hy => ho.contDiffAt (Metric.isOpen_ball.mem_nhds (hs y hy).2))
    (fun y hy => he _ (hs y hy).2)⟩

theorem holo_locally_exact_two (hx : x ∈ U) (a : formModule volumeLaw U) :
    ∃ (D : Opens V) (h : D ≤ U), x ∈ D ∧
      ∃ b : formModule covectorLaw D, holoCurl D b = restrictForm volumeLaw h a := by
  obtain ⟨r, D, hr, hd, h, hb, hs⟩ := chart_ball hx
  obtain ⟨f, ho, he⟩ := holo_two_ball hr ((readForm_smooth volumeLaw a x).mono hb)
  refine ⟨D, h, hd, lift_chart_primitive curlOp a (i := x) h (fun y hy => (hs y hy).1)
    f (fun y hy => ho.contDiffAt (Metric.isOpen_ball.mem_nhds (hs y hy).2))
    (fun y hy => he _ (hs y hy).2)⟩

end QHD.StacksBridge.HodgeComparison
