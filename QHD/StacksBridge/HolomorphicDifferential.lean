import QHD.StacksBridge.HolomorphicSections

/-! # The exterior differential in local frames -/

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

variable {R : FormLaw E} {S : FormLaw F} (d : FormOperator R S)

def differentialValues (a : formModule R U) : U → F :=
  fun y => d.run (readForm R a.val y.val) (surfaceChart y.val y.val)

theorem read_constant (c : ℂ) (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    readForm functionLaw (fun _ : U => c) i =ᶠ[𝓝 (surfaceChart i x)] fun _ => c := by
  filter_upwards [chartDomain_near hi hx] with z hz
  have h : (surfaceChart i).symm z ∈ U := hz.2
  simp only [readForm, dif_pos h] <;> rfl

def holoConstant (U : Opens V) : ℂ →ₗ[ℂ] formModule functionLaw U where
  toFun c := ⟨fun _ => c, by
    intro i x hx hi
    exact contDiffAt_const.congr_of_eventuallyEq (read_constant c hi hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem differential_read (a : formModule R U)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    readForm S (differentialValues d a) i (surfaceChart i x) =
      d.run (readForm R a.val i) (surfaceChart i x) := by
  have hs := mem_chart_source CPlane x
  have h : ContDiffAt ℂ ∞ (readForm R a.val x)
      (rechart i x (surfaceChart i x)) := by
    rw [rechart_apply x hi]
    exact a.property x x hx hs
  rw [readForm_at S _ hi hx, d.germ (readForm_change R a.val hi hs hx),
    d.natural (rechart_smooth hi hs) h]
  unfold pullForm
  rw [rechart_apply x hi] <;> rfl

theorem differential_smooth (a : formModule R U) :
    differentialValues d a ∈ formModule S U := by
  intro i x hx hi
  apply (d.smooth (a.property i x hx hi)).congr_of_eventuallyEq
  filter_upwards [chartDomain_near hi hx] with z hz
  have e := differential_read d a (i := i) (x := (surfaceChart i).symm z)
    ((surfaceChart i).map_target hz.1) hz.2
  rw [(surfaceChart i).right_inv hz.1] at e
  exact e

def formDifferential (U : Opens V) : formModule R U →ₗ[ℂ] formModule S U where
  toFun a := ⟨differentialValues d a, differential_smooth d a⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change d.run (readForm R (a.val + b.val) y.val) (surfaceChart y.val y.val) = _
    rw [readForm_add]
    have hy := mem_chart_source CPlane y.val
    exact d.add (a.property y.val y.val y.property hy) (b.property y.val y.val y.property hy)
  map_smul' t a := by
    apply Subtype.ext
    funext y
    change d.run (readForm R (t • a.val) y.val) (surfaceChart y.val y.val) = _
    rw [readForm_smul]
    exact d.smul (a.property y.val y.val y.property (mem_chart_source CPlane y.val)) t

theorem differential_restrict (h : D ≤ U) (a : formModule R U) :
    formDifferential d D (restrictForm R h a) =
      restrictForm S h (formDifferential d U a) := by
  apply Subtype.ext
  funext y
  exact d.germ (readForm_congr R (restrictForm R h a).val a.val h
    (fun _ _ => rfl) (mem_chart_source CPlane y.val) y.property)

abbrev holoGrad (U : Opens V) := formDifferential gradientOp U
abbrev holoCurl (U : Opens V) := formDifferential curlOp U

theorem holo_d_squared (a : formModule functionLaw U) :
    holoCurl U (holoGrad U a) = 0 := by
  apply Subtype.ext
  funext y
  let i := y.val
  have hi := mem_chart_source CPlane i
  have e : readForm covectorLaw (holoGrad U a).val i =ᶠ[𝓝 (surfaceChart i i)]
      fderiv ℂ (readForm functionLaw a.val i) := by
    filter_upwards [chartDomain_near hi (show i ∈ U from y.property)] with z hz
    have h := differential_read gradientOp a (i := i) (x := (surfaceChart i).symm z)
      ((surfaceChart i).map_target hz.1) hz.2
    rw [(surfaceChart i).right_inv hz.1] at h
    exact h
  exact (curlOp.germ e).trans (curlC_gradient (a.property i i y.property hi))

theorem gradient_constant (U : Opens V) (c : ℂ) : holoGrad U (holoConstant U c) = 0 := by
  apply Subtype.ext
  funext y
  have e := (read_constant c (mem_chart_source CPlane y.val) y.property).fderiv_eq (𝕜 := ℂ)
  rw [fderiv_fun_const] at e
  exact e

end QHD.StacksBridge.HodgeComparison
