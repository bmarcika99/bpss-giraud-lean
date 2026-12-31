import QHD.StacksBridge.HolomorphicCharts

/-! # Sections of holomorphic forms

A section stores coefficients in the frame at each point. Its
coefficients in any fixed chart must be holomorphic. Values of
coordinate functions outside their domains are immaterial.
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
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {U D : Opens V} {i j x : V}

def readForm (R : FormLaw E) (a : U → E) (i : V) (z : CPlane) : E := by
  classical
  let y := (surfaceChart i).symm z
  exact if h : y ∈ U then R.pull (chartJac i y y) (a ⟨y, h⟩) else 0

theorem readForm_at (R : FormLaw E) (a : U → E)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    readForm R a i (surfaceChart i x) = R.pull (chartJac i x x) (a ⟨x, hx⟩) := by
  classical
  simp only [readForm, (surfaceChart i).left_inv hi, dif_pos hx]

theorem readForm_self (R : FormLaw E) (a : U → E) (hx : x ∈ U) :
    readForm R a x (surfaceChart x x) = a ⟨x, hx⟩ := by
  rw [readForm_at R a (mem_chart_source CPlane x) hx,
    chartJac_self (mem_chart_source CPlane x), R.ident]

theorem readForm_zero (R : FormLaw E) (U : Opens V) (i : V) :
    readForm R (0 : U → E) i = 0 := by
  funext z
  simp [readForm]

theorem readForm_add (R : FormLaw E) (a b : U → E) (i : V) :
    readForm R (a + b) i = readForm R a i + readForm R b i := by
  funext z
  simp only [readForm, Pi.add_apply]
  split <;> simp

theorem readForm_smul (R : FormLaw E) (c : ℂ) (a : U → E) (i : V) :
    readForm R (c • a) i = c • readForm R a i := by
  funext z
  simp only [readForm, Pi.smul_apply]
  split <;> simp

def formModule (R : FormLaw E) (U : Opens V) : Submodule ℂ (U → E) where
  carrier := {a | ∀ (i x : V), x ∈ U → x ∈ (surfaceChart i).source →
    ContDiffAt ℂ ∞ (readForm R a i) (surfaceChart i x)}
  zero_mem' := by
    intro i x _ _
    rw [readForm_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb i x hx hi
    rw [readForm_add]
    exact (ha i x hx hi).add (hb i x hx hi)
  smul_mem' := by
    intro c a ha i x hx hi
    rw [readForm_smul]
    exact (ha i x hx hi).const_smul c

theorem readForm_smooth (R : FormLaw E) (a : formModule R U) (i : V) :
    ContDiffOn ℂ ∞ (readForm R a.val i) (chartDomain i U) := by
  intro z hz
  have h := a.property i ((surfaceChart i).symm z) hz.2 ((surfaceChart i).map_target hz.1)
  rw [(surfaceChart i).right_inv hz.1] at h
  exact h.contDiffWithinAt

theorem readForm_congr (R : FormLaw E) (a : D → E) (b : U → E)
    (h : D ≤ U) (hab : ∀ (y : V) (hy : y ∈ D), a ⟨y, hy⟩ = b ⟨y, h hy⟩)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ D) :
    readForm R a i =ᶠ[𝓝 (surfaceChart i x)] readForm R b i := by
  filter_upwards [chartDomain_near hi hx] with z hz
  let y := (surfaceChart i).symm z
  have hy : y ∈ D := hz.2
  have hs : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readForm_at R a hs hy, readForm_at R b hs (h hy), hab y hy]

def restrictForm (R : FormLaw E) (h : D ≤ U) : formModule R U →ₗ[ℂ] formModule R D where
  toFun a := ⟨fun y => a.val ⟨y.val, h y.property⟩, by
    intro i x hx hi
    exact (a.property i x (h hx) hi).congr_of_eventuallyEq
      (readForm_congr R _ a.val h (fun _ _ => rfl) hi hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem readForm_change (R : FormLaw E) (a : U → E)
    (hi : x ∈ (surfaceChart i).source) (hj : x ∈ (surfaceChart j).source) (hx : x ∈ U) :
    readForm R a i =ᶠ[𝓝 (surfaceChart i x)] pullForm R (rechart i j) (readForm R a j) := by
  let W : Opens V := ⟨(surfaceChart j).source, (surfaceChart j).open_source⟩
  filter_upwards [chartDomain_near hi hx, chartDomain_near hi (U := W) hj] with z hz hz'
  let y := (surfaceChart i).symm z
  have hy : y ∈ U := hz.2
  have h₁ : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
  have h₂ : y ∈ (surfaceChart j).source := hz'.2
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readForm_at R a h₁ hy]
  unfold pullForm
  rw [rechart_apply j h₁, readForm_at R a h₂ hy]
  change _ = R.pull (chartJac i j y) (R.pull (chartJac j y y) _)
  rw [R.comp, chartJac_comp h₁ h₂ (mem_chart_source CPlane y)]

def chartValues (R : FormLaw E) (U : Opens V) (i : V) (f : CPlane → E) : U → E :=
  fun y => R.pull (chartJac y.val i y.val) (f (surfaceChart i y.val))

theorem chartValues_read (R : FormLaw E) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hj : x ∈ (surfaceChart j).source) (hx : x ∈ U) :
    readForm R (chartValues R U i f) j =ᶠ[𝓝 (surfaceChart j x)] pullForm R (rechart j i) f := by
  filter_upwards [chartDomain_near hj hx] with z hz
  let y := (surfaceChart j).symm z
  have hy : y ∈ U := hz.2
  have hs : y ∈ (surfaceChart j).source := (surfaceChart j).map_target hz.1
  have e : surfaceChart j y = z := (surfaceChart j).right_inv hz.1
  rw [← e, readForm_at R _ hs hy]
  unfold pullForm
  rw [rechart_apply i hs]
  change R.pull (chartJac j y y) (R.pull (chartJac y i y) _) = R.pull (chartJac j i y) _
  rw [R.comp, chartJac_comp hs (mem_chart_source CPlane y) (hU y hy)]

def fromChart (R : FormLaw E) (i : V) (U : Opens V) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hf : ∀ y ∈ U, ContDiffAt ℂ ∞ f (surfaceChart i y)) : formModule R U :=
  ⟨chartValues R U i f, by
    intro j x hx hj
    have hc : ContDiffAt ℂ ∞ f (rechart j i (surfaceChart j x)) := by
      rw [rechart_apply i hj]
      exact hf x hx
    exact (pullForm_smooth R (rechart_smooth hj (hU x hx)) hc).congr_of_eventuallyEq
      (chartValues_read R f hU hj hx)⟩

theorem fromChart_read (R : FormLaw E) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hf : ∀ y ∈ U, ContDiffAt ℂ ∞ f (surfaceChart i y)) (hx : x ∈ U) :
    readForm R (fromChart R i U f hU hf).val i =ᶠ[𝓝 (surfaceChart i x)] f := by
  filter_upwards [chartDomain_near (hU x hx) hx] with z hz
  let y := (surfaceChart i).symm z
  have hy : y ∈ U := hz.2
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readForm_at R _ (hU y hy) hy]
  change R.pull (chartJac i y y) (R.pull (chartJac y i y) (f (surfaceChart i y))) = _
  rw [R.comp, chartJac_comp (hU y hy) (mem_chart_source CPlane y) (hU y hy),
    chartJac_self (hU y hy), R.ident]

theorem form_ext_chart (R : FormLaw E) (a b : formModule R U)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (h : ∀ y ∈ U, readForm R a.val i (surfaceChart i y) =
      readForm R b.val i (surfaceChart i y)) : a = b := by
  apply Subtype.ext
  funext y
  have go (t : formModule R U) :
      R.pull (chartJac y.val i y.val) (readForm R t.val i (surfaceChart i y.val)) =
        t.val y := by
    have hy := mem_chart_source CPlane y.val
    have hi := hU y.val y.property
    rw [readForm_at R t.val hi y.property, R.comp, chartJac_comp hy hi hy, chartJac_self hy, R.ident]
  exact (go a).symm.trans ((congrArg (R.pull (chartJac y.val i y.val))
    (h y.val y.property)).trans (go b))

end QHD.StacksBridge.HodgeComparison
