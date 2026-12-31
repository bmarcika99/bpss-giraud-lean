import QHD.StacksBridge.AnalyticFiniteProjection
import QHD.StacksBridge.AnalyticFibreTrace
import QHD.StacksBridge.AnalyticAffineGerms
import QHD.StacksBridge.AnalyticStructureSheaf
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! # Testing local sheets in regular coordinates

An affine presentation embeds the space of complex points into a finite
product. Differentiability of the regular coordinates implies continuity
of the branch and allows composition with each local analytic expression.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 360000

variable {σ : Type} [Fintype σ]

variable {Y : Scheme.{0}} (r : Y ⟶ complexSpec) [LocallyOfFiniteType r] {U : Y.Opens}

theorem differentiable_on_branch (hU : IsAffineOpen U)
    (b : (σ → ℂ) → domain r (𝟙 complexSpec) U) {y : σ → ℂ}
    (hb : ∀ a, DifferentiableAt ℂ (fun u => chartValue r U (b u) a) y)
    (f : domain r (𝟙 complexSpec) U → ℂ) (hf : IsAnalyticSection f) :
    DifferentiableAt ℂ (fun u => f (b u)) y := by
  letI : Algebra Γ(complexSpec,⊤) Γ(Y,U) := (r.appLE ⊤ U le_top).hom.toAlgebra
  have ht : Algebra.FiniteType Γ(complexSpec,⊤) Γ(Y,U) :=
    r.finiteType_appLE (isAffineOpen_top complexSpec) hU le_top
  obtain ⟨n, F, hF⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ht
  let a : Fin n → Γ(Y,U) := F ∘ MvPolynomial.X
  have onto : Function.Surjective (presentation r a) := by
    rw [MvPolynomial.aeval_unique F] at hF
    exact hF
  let C := coordinates r (𝟙 complexSpec) a
  have hc : DifferentiableAt ℂ (C ∘ b) y := differentiableAt_pi.mpr fun i => hb (a i)
  have hc' : Tendsto b (𝓝 y) (𝓝 (b y)) :=
    (coordinates_closedEmbedding r (𝟙 complexSpec) a hU onto).tendsto_nhds_iff.mpr hc.continuousAt
  have ht' : Tendsto (fun u => (b u).val) (𝓝 y) (𝓝 (b y).val) :=
    (continuous_subtypeVal.tendsto (b y)).comp hc'
  have h₀ : center (b y).val ∈ U := (b y).property
  obtain ⟨G, hG, eG⟩ := (expression_in_chart_iff h₀ a hU onto f).mp (hf (b y).val h₀)
  rw [localCoordinates_eq h₀ a (b y).val h₀] at hG
  have hG' : DifferentiableAt ℂ G ((C ∘ b) y) := hG.differentiableAt (by simp)
  apply (hG'.comp y hc).congr_of_eventuallyEq
  filter_upwards [ht'.eventually eG] with u hu
  exact (hu (b u).property).trans (congrArg G (localCoordinates_eq h₀ a (b u).val (b u).property))

theorem hasLocalSheets_of_coordinates (hU : IsAffineOpen U)
    (π : domain r (𝟙 complexSpec) U → σ → ℂ) {D : MvPolynomial σ ℂ} {m : ℕ}
    (hs : HasCoordinateSheets π (chartValue r U) D m) :
    HasLocalSheets π D m (analyticRing (domain r (𝟙 complexSpec) U)) := by
  intro y hy
  obtain ⟨b, hb, hd⟩ := hs y hy
  exact ⟨b, hb, fun i f hf => differentiable_on_branch r hU (b i) (hd i) f hf⟩

end QHD.StacksBridge.Analytification
