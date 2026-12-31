import QHD.StacksBridge.HolomorphicModule
import Mathlib.LinearAlgebra.Prod

/-! # Local frames of holomorphic one-forms and two-forms

Evaluation on the two coordinate vectors and on their ordered pair
gives linear equivalences over the entire ring of holomorphic functions.
The coefficient maps commute with restriction to smaller opens of the chart.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 300000

open Set Filter TopologicalSpace IsManifold
open scoped Topology ContDiff Manifold

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  {U D : Opens V} {i : V}

variable [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  (h : ∀ x ∈ U, x ∈ (surfaceChart i).source)

def volumeCoefficient : formsOver volumeLaw U →ₗ[↥(holoRing U)] holoRing U :=
  chartCoefficient volumeLaw h (ContinuousLinearMap.id ℂ ℂ)

theorem volumeCoefficient_bijective : Function.Bijective (volumeCoefficient h) := by
  constructor
  · intro a b hab
    apply form_ext_chart volumeLaw a b h
    intro x hx
    exact congrArg (fun t : holoRing U => t.val ⟨x, hx⟩) hab
  · intro g
    let f := readForm functionLaw g.val i
    have hf : ∀ x ∈ U, ContDiffAt ℂ ∞ f (surfaceChart i x) :=
      fun x hx => g.property i x hx (h x hx)
    refine ⟨fromChart volumeLaw i U f h hf, ?_⟩
    apply Subtype.ext
    funext x
    exact (fromChart_read volumeLaw f h hf x.property).self_of_nhds.trans
      (readForm_at functionLaw g.val (h x.val x.property) x.property)

def volumeFrame : formsOver volumeLaw U ≃ₗ[↥(holoRing U)] holoRing U :=
  LinearEquiv.ofBijective (volumeCoefficient h) (volumeCoefficient_bijective h)

def covectorCoefficients :
    formsOver covectorLaw U →ₗ[↥(holoRing U)] (holoRing U × holoRing U) :=
  (chartCoefficient covectorLaw h (ContinuousLinearMap.apply ℂ ℂ axisX)).prod
    (chartCoefficient covectorLaw h (ContinuousLinearMap.apply ℂ ℂ axisY))

theorem covectorCoefficients_injective : Function.Injective (covectorCoefficients h) := by
  intro a b hab
  apply form_ext_chart covectorLaw a b h
  intro x hx
  let l := readForm covectorLaw a.val i (surfaceChart i x)
  let r := readForm covectorLaw b.val i (surfaceChart i x)
  have ex : l axisX = r axisX :=
    congrArg (fun t : holoRing U × holoRing U => t.1.val ⟨x, hx⟩) hab
  have ey : l axisY = r axisY :=
    congrArg (fun t : holoRing U × holoRing U => t.2.val ⟨x, hx⟩) hab
  change l = r
  apply ContinuousLinearMap.ext
  intro w
  rw [← axes_expand w, map_add, map_add, map_smul, map_smul, map_smul, map_smul, ex, ey]

theorem covectorCoefficients_surjective : Function.Surjective (covectorCoefficients h) := by
  rintro ⟨g, k⟩
  let f : CPlane → PlaneDual := fun z =>
    readForm functionLaw g.val i z • ContinuousLinearMap.fst ℂ ℂ ℂ +
    readForm functionLaw k.val i z • ContinuousLinearMap.snd ℂ ℂ ℂ
  have hf : ∀ x ∈ U, ContDiffAt ℂ ∞ f (surfaceChart i x) := by
    intro x hx
    exact ((g.property i x hx (h x hx)).smul_const (ContinuousLinearMap.fst ℂ ℂ ℂ)).add
      ((k.property i x hx (h x hx)).smul_const (ContinuousLinearMap.snd ℂ ℂ ℂ))
  let a := fromChart covectorLaw i U f h hf
  have he (x : U) : readForm covectorLaw a.val i (surfaceChart i x.val) =
      g.val x • ContinuousLinearMap.fst ℂ ℂ ℂ + k.val x • ContinuousLinearMap.snd ℂ ℂ ℂ := by
    refine (fromChart_read covectorLaw f h hf x.property).self_of_nhds.trans ?_
    unfold f
    rw [readForm_at functionLaw g.val (h x.val x.property) x.property,
      readForm_at functionLaw k.val (h x.val x.property) x.property] <;> rfl
  refine ⟨a, Prod.ext ?_ ?_⟩
  · apply Subtype.ext
    funext x
    change readForm covectorLaw a.val i (surfaceChart i x.val) axisX = g.val x
    rw [he x]
    change g.val x * 1 + k.val x * 0 = g.val x
    simp
  · apply Subtype.ext
    funext x
    change readForm covectorLaw a.val i (surfaceChart i x.val) axisY = k.val x
    rw [he x]
    change g.val x * 0 + k.val x * 1 = k.val x
    simp

def covectorFrame :
    formsOver covectorLaw U ≃ₗ[↥(holoRing U)] (holoRing U × holoRing U) :=
  LinearEquiv.ofBijective (covectorCoefficients h)
    ⟨covectorCoefficients_injective h, covectorCoefficients_surjective h⟩

theorem volumeFrame_restrict (k : D ≤ U) (a : formsOver volumeLaw U) :
    volumeFrame (i := i) (U := D) (fun x hx => h x (k hx)) (restrictForm volumeLaw k a) =
      restrictHolo k (volumeFrame h a) :=
  chartCoefficient_restrict volumeLaw h (ContinuousLinearMap.id ℂ ℂ) a k

theorem covectorFrame_restrict (k : D ≤ U) (a : formsOver covectorLaw U) :
    covectorFrame (i := i) (U := D) (fun x hx => h x (k hx)) (restrictForm covectorLaw k a) =
      (restrictHolo k (covectorFrame h a).1, restrictHolo k (covectorFrame h a).2) :=
  Prod.ext (chartCoefficient_restrict covectorLaw h (ContinuousLinearMap.apply ℂ ℂ axisX) a k)
    (chartCoefficient_restrict covectorLaw h (ContinuousLinearMap.apply ℂ ℂ axisY) a k)

/-- The same coordinate maps on the complex vector spaces used in the de Rham complex. -/
def volumeFrameC : formModule volumeLaw U ≃ₗ[ℂ] formModule functionLaw U where
  toFun a := volumeFrame h a
  invFun g := (volumeFrame h).symm g
  left_inv a := (volumeFrame h).symm_apply_apply a
  right_inv g := (volumeFrame h).apply_symm_apply g
  map_add' a b := (volumeFrame h).map_add a b
  map_smul' c a := (volumeFrame h).map_smul (algebraMap ℂ (↥(holoRing U)) c) a

def covectorFrameC :
    formModule covectorLaw U ≃ₗ[ℂ] (formModule functionLaw U × formModule functionLaw U) where
  toFun a := covectorFrame h a
  invFun g := (covectorFrame h).symm g
  left_inv a := (covectorFrame h).symm_apply_apply a
  right_inv g := (covectorFrame h).apply_symm_apply g
  map_add' a b := (covectorFrame h).map_add a b
  map_smul' c a := (covectorFrame h).map_smul (algebraMap ℂ (↥(holoRing U)) c) a

end QHD.StacksBridge.HodgeComparison
