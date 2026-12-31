import QHD.StacksBridge.DolbeaultNaturality
import QHD.StacksBridge.HolomorphicSections

/-! # Smooth sections and differentials in a fixed complex atlas -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter
open scoped Topology ContDiff
open TopologicalSpace IsManifold
open scoped Manifold

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]
variable {U D : Opens V} {i j x : V}

def readSmooth (R : SmoothLaw E) (a : U → E) (i : V) (z : CPlane) : E := by
  classical
  let y := (surfaceChart i).symm z
  exact if h : y ∈ U then R.pull (chartJac i y y) (a ⟨y, h⟩) else 0

theorem readSmooth_at (R : SmoothLaw E) (a : U → E)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    readSmooth R a i (surfaceChart i x) = R.pull (chartJac i x x) (a ⟨x, hx⟩) := by
  classical
  simp only [readSmooth, (surfaceChart i).left_inv hi, dif_pos hx]

theorem readSmooth_self (R : SmoothLaw E) (a : U → E) (hx : x ∈ U) :
    readSmooth R a x (surfaceChart x x) = a ⟨x, hx⟩ := by
  rw [readSmooth_at R a (mem_chart_source CPlane x) hx,
    chartJac_self (mem_chart_source CPlane x), R.ident]

theorem readSmooth_zero (R : SmoothLaw E) (U : Opens V) (i : V) :
    readSmooth R (0 : U → E) i = 0 := by
  funext z
  simp [readSmooth]

theorem readSmooth_add (R : SmoothLaw E) (a b : U → E) (i : V) :
    readSmooth R (a + b) i = readSmooth R a i + readSmooth R b i := by
  funext z
  simp only [readSmooth, Pi.add_apply]
  split <;> simp

theorem readSmooth_smul (R : SmoothLaw E) (c : ℂ) (a : U → E) (i : V) :
    readSmooth R (c • a) i = c • readSmooth R a i := by
  funext z
  simp only [readSmooth, Pi.smul_apply]
  split <;> simp

def smoothModule (R : SmoothLaw E) (U : Opens V) : Submodule ℂ (U → E) where
  carrier := {a | ∀ (i x : V), x ∈ U → x ∈ (surfaceChart i).source →
    ContDiffAt ℝ ∞ (readSmooth R a i) (surfaceChart i x)}
  zero_mem' := by
    intro i x _ _
    rw [readSmooth_zero]
    exact contDiffAt_const
  add_mem' := by
    intro a b ha hb i x hx hi
    rw [readSmooth_add]
    exact (ha i x hx hi).add (hb i x hx hi)
  smul_mem' := by
    intro c a ha i x hx hi
    rw [readSmooth_smul]
    exact (ha i x hx hi).const_smul c

theorem readSmooth_smooth (R : SmoothLaw E) (a : smoothModule R U) (i : V) :
    ContDiffOn ℝ ∞ (readSmooth R a.val i) (chartDomain i U) := by
  intro z hz
  have h := a.property i ((surfaceChart i).symm z) hz.2 ((surfaceChart i).map_target hz.1)
  rw [(surfaceChart i).right_inv hz.1] at h
  exact h.contDiffWithinAt

theorem readSmooth_congr (R : SmoothLaw E) (a : D → E) (b : U → E)
    (h : D ≤ U) (hab : ∀ (y : V) (hy : y ∈ D), a ⟨y, hy⟩ = b ⟨y, h hy⟩)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ D) :
    readSmooth R a i =ᶠ[𝓝 (surfaceChart i x)] readSmooth R b i := by
  filter_upwards [chartDomain_near hi hx] with z hz
  let y := (surfaceChart i).symm z
  have hy : y ∈ D := hz.2
  have hs : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readSmooth_at R a hs hy, readSmooth_at R b hs (h hy), hab y hy]

def restrictSmooth (R : SmoothLaw E) (h : D ≤ U) : smoothModule R U →ₗ[ℂ] smoothModule R D where
  toFun a := ⟨fun y => a.val ⟨y.val, h y.property⟩, by
    intro i x hx hi
    exact (a.property i x (h hx) hi).congr_of_eventuallyEq
      (readSmooth_congr R _ a.val h (fun _ _ => rfl) hi hx)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]

theorem readSmooth_change (R : SmoothLaw E) (a : U → E)
    (hi : x ∈ (surfaceChart i).source) (hj : x ∈ (surfaceChart j).source) (hx : x ∈ U) :
    readSmooth R a i =ᶠ[𝓝 (surfaceChart i x)] pullSmooth R (rechart i j) (readSmooth R a j) := by
  let W : Opens V := ⟨(surfaceChart j).source, (surfaceChart j).open_source⟩
  filter_upwards [chartDomain_near hi hx, chartDomain_near hi (U := W) hj] with z hz hz'
  let y := (surfaceChart i).symm z
  have hy : y ∈ U := hz.2
  have h₁ : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
  have h₂ : y ∈ (surfaceChart j).source := hz'.2
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readSmooth_at R a h₁ hy]
  unfold pullSmooth
  rw [rechart_apply j h₁, readSmooth_at R a h₂ hy]
  change _ = R.pull (chartJac i j y) (R.pull (chartJac j y y) _)
  rw [R.comp, chartJac_comp h₁ h₂ (mem_chart_source CPlane y)]

def smoothChartValues (R : SmoothLaw E) (U : Opens V) (i : V) (f : CPlane → E) : U → E :=
  fun y => R.pull (chartJac y.val i y.val) (f (surfaceChart i y.val))

theorem smoothChartValues_read (R : SmoothLaw E) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hj : x ∈ (surfaceChart j).source) (hx : x ∈ U) :
    readSmooth R (smoothChartValues R U i f) j =ᶠ[𝓝 (surfaceChart j x)] pullSmooth R (rechart j i) f := by
  filter_upwards [chartDomain_near hj hx] with z hz
  let y := (surfaceChart j).symm z
  have hy : y ∈ U := hz.2
  have hs : y ∈ (surfaceChart j).source := (surfaceChart j).map_target hz.1
  have e : surfaceChart j y = z := (surfaceChart j).right_inv hz.1
  rw [← e, readSmooth_at R _ hs hy]
  unfold pullSmooth
  rw [rechart_apply i hs]
  change R.pull (chartJac j y y) (R.pull (chartJac y i y) _) = R.pull (chartJac j i y) _
  rw [R.comp, chartJac_comp hs (mem_chart_source CPlane y) (hU y hy)]

def smoothFromChart (R : SmoothLaw E) (i : V) (U : Opens V) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f (surfaceChart i y)) : smoothModule R U :=
  ⟨smoothChartValues R U i f, by
    intro j x hx hj
    have hc : ContDiffAt ℝ ∞ f (rechart j i (surfaceChart j x)) := by
      rw [rechart_apply i hj]
      exact hf x hx
    exact (pullSmooth_smooth R (rechart_smooth hj (hU x hx)) hc).congr_of_eventuallyEq
      (smoothChartValues_read R f hU hj hx)⟩

theorem smoothFromChart_read (R : SmoothLaw E) (f : CPlane → E)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (hf : ∀ y ∈ U, ContDiffAt ℝ ∞ f (surfaceChart i y)) (hx : x ∈ U) :
    readSmooth R (smoothFromChart R i U f hU hf).val i =ᶠ[𝓝 (surfaceChart i x)] f := by
  filter_upwards [chartDomain_near (hU x hx) hx] with z hz
  let y := (surfaceChart i).symm z
  have hy : y ∈ U := hz.2
  have e : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
  rw [← e, readSmooth_at R _ (hU y hy) hy]
  change R.pull (chartJac i y y) (R.pull (chartJac y i y) (f (surfaceChart i y))) = _
  rw [R.comp, chartJac_comp (hU y hy) (mem_chart_source CPlane y) (hU y hy),
    chartJac_self (hU y hy), R.ident]

theorem smooth_ext_chart (R : SmoothLaw E) (a b : smoothModule R U)
    (hU : ∀ y ∈ U, y ∈ (surfaceChart i).source)
    (h : ∀ y ∈ U, readSmooth R a.val i (surfaceChart i y) =
      readSmooth R b.val i (surfaceChart i y)) : a = b := by
  apply Subtype.ext
  funext y
  have go (t : smoothModule R U) :
      R.pull (chartJac y.val i y.val) (readSmooth R t.val i (surfaceChart i y.val)) =
        t.val y := by
    have hy := mem_chart_source CPlane y.val
    have hi := hU y.val y.property
    rw [readSmooth_at R t.val hi y.property, R.comp, chartJac_comp hy hi hy, chartJac_self hy, R.ident]
  exact (go a).symm.trans ((congrArg (R.pull (chartJac y.val i y.val))
    (h y.val y.property)).trans (go b))

variable {R : SmoothLaw E} {S : SmoothLaw F} (d : SmoothOperator R S)

def smoothValues (a : smoothModule R U) : U → F :=
  fun y => d.run (readSmooth R a.val y.val) (surfaceChart y.val y.val)

theorem smoothDifferential_read (a : smoothModule R U)
    (hi : x ∈ (surfaceChart i).source) (hx : x ∈ U) :
    readSmooth S (smoothValues d a) i (surfaceChart i x) =
      d.run (readSmooth R a.val i) (surfaceChart i x) := by
  have hs := mem_chart_source CPlane x
  have h : ContDiffAt ℝ ∞ (readSmooth R a.val x)
      (rechart i x (surfaceChart i x)) := by
    rw [rechart_apply x hi]
    exact a.property x x hx hs
  rw [readSmooth_at S _ hi hx, d.germ (readSmooth_change R a.val hi hs hx),
    d.natural (rechart_smooth hi hs) h]
  unfold pullSmooth
  rw [rechart_apply x hi] <;> rfl

theorem smoothValues_mem (a : smoothModule R U) :
    smoothValues d a ∈ smoothModule S U := by
  intro i x hx hi
  apply (d.smooth (a.property i x hx hi)).congr_of_eventuallyEq
  filter_upwards [chartDomain_near hi hx] with z hz
  have e := smoothDifferential_read d a (i := i) (x := (surfaceChart i).symm z)
    ((surfaceChart i).map_target hz.1) hz.2
  rw [(surfaceChart i).right_inv hz.1] at e
  exact e

def smoothDifferential (U : Opens V) : smoothModule R U →ₗ[ℂ] smoothModule S U where
  toFun a := ⟨smoothValues d a, smoothValues_mem d a⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    change d.run (readSmooth R (a.val + b.val) y.val) (surfaceChart y.val y.val) = _
    rw [readSmooth_add]
    have hy := mem_chart_source CPlane y.val
    exact d.add (a.property y.val y.val y.property hy) (b.property y.val y.val y.property hy)
  map_smul' t a := by
    apply Subtype.ext
    funext y
    change d.run (readSmooth R (t • a.val) y.val) (surfaceChart y.val y.val) = _
    rw [readSmooth_smul]
    exact d.smul (a.property y.val y.val y.property (mem_chart_source CPlane y.val)) t

theorem smoothDifferential_restrict (h : D ≤ U) (a : smoothModule R U) :
    smoothDifferential d D (restrictSmooth R h a) =
      restrictSmooth S h (smoothDifferential d U a) := by
  apply Subtype.ext
  funext y
  exact d.germ (readSmooth_congr R (restrictSmooth R h a).val a.val h
    (fun _ _ => rfl) (mem_chart_source CPlane y.val) y.property)

theorem smooth_chart_closed (d : SmoothOperator R S) {a : smoothModule R U}
    (h : smoothDifferential d U a = 0) (i : V) :
    ∀ z ∈ chartDomain i U, d.run (readSmooth R a.val i) z = 0 := by
  intro z hz
  have e := smoothDifferential_read d a (i := i) (x := (surfaceChart i).symm z)
    ((surfaceChart i).map_target hz.1) hz.2
  change readSmooth S (smoothDifferential d U a).val i _ = _ at e
  rw [(surfaceChart i).right_inv hz.1, h] at e
  exact e.symm.trans (congrFun (readSmooth_zero S U i) z)

theorem lift_smooth_primitive (d : SmoothOperator R S) (a : smoothModule S U)
    (h : D ≤ U) (hD : ∀ y ∈ D, y ∈ (surfaceChart i).source)
    (f : CPlane → E) (hf : ∀ y ∈ D, ContDiffAt ℝ ∞ f (surfaceChart i y))
    (he : ∀ y ∈ D, d.run f (surfaceChart i y) = readSmooth S a.val i (surfaceChart i y)) :
    ∃ b : smoothModule R D, smoothDifferential d D b = restrictSmooth S h a := by
  let b := smoothFromChart R i D f hD hf
  refine ⟨b, smooth_ext_chart S _ _ hD ?_⟩
  intro y hy
  have hs := hD y hy
  have e := readSmooth_congr S (restrictSmooth S h a).val a.val h (fun _ _ => rfl) hs hy
  exact (smoothDifferential_read d b hs hy).trans
    ((d.germ (smoothFromChart_read R f hD hf hy)).trans ((he y hy).trans e.self_of_nhds.symm))

end QHD.StacksBridge.HodgeComparison.Dolbeault
