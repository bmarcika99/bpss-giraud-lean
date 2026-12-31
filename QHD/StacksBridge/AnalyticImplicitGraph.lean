import QHD.StacksBridge.HolomorphicPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local holomorphic graphs from an invertible Jacobian

Invert the combined map consisting of the two proposed parameters and
the local equations, then restrict its inverse to the zero slice.
-/

noncomputable section

open TopologicalSpace Filter
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 330000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

theorem implicit_graph {Z : Set E} {z : E} (hz : z ∈ Z)
    (π : E → CPlane) (φ : E → F) (hp : ContDiff ℂ ω π) (hf : ContDiff ℂ ω φ)
    (eqs : ∀ᶠ y in 𝓝 z, y ∈ Z ↔ φ y = 0)
    (L : E ≃L[ℂ] (CPlane × F))
    (jac : HasFDerivAt (fun y => (π y, φ y)) (L : E →L[ℂ] (CPlane × F)) z) :
    ∃ (W : Set E) (T : Set CPlane) (g : CPlane → E),
      IsOpen W ∧ z ∈ W ∧ IsOpen T ∧
      (∀ y ∈ Z, y ∈ W → π y ∈ T ∧ g (π y) = y) ∧
      ∀ t ∈ T, g t ∈ Z ∧ g t ∈ W ∧ π (g t) = t ∧ ContDiffAt ℂ ∞ g t := by
  let f := fun y => (π y, φ y)
  let s := fun t : CPlane => (t, (0 : F))
  have hs : ContDiff ℂ ∞ s := contDiff_id.prodMk contDiff_const
  have hd : ContDiff ℂ ω f := hp.prodMk hf
  have h : ContDiffAt ℂ ω f z := hd.contDiffAt
  have hn : (ω : ℕ∞ω) ≠ 0 := ne_of_beq_false rfl
  let e := h.toOpenPartialHomeomorph f jac hn
  have he : z ∈ e.source := h.mem_toOpenPartialHomeomorph_source jac hn
  have inv : ContDiffAt ℂ ω e.symm (f z) := h.to_localInverse jac hn
  have hloc : {y | y ∈ Z ↔ φ y = 0} ∈ 𝓝 z := eqs
  have hreg : {y | ContDiffAt ℂ ω e.symm y} ∈ 𝓝 (f z) :=
    inv.eventually (ne_of_beq_false rfl)
  obtain ⟨U, hU, ho, hu⟩ := mem_nhds_iff.mp hloc
  obtain ⟨N, hN, hno, hnz⟩ := mem_nhds_iff.mp hreg
  let W := (e.source ∩ U) ∩ f ⁻¹' N
  let T := s ⁻¹' ((e.target ∩ e.symm ⁻¹' U) ∩ N)
  have oW : IsOpen W :=
    (e.open_source.inter ho).inter (hno.preimage hd.continuous)
  have oT : IsOpen T :=
    ((e.isOpen_inter_preimage_symm ho).inter hno).preimage hs.continuous
  refine ⟨W, T, e.symm ∘ s, oW, ⟨⟨he, hu⟩, hnz⟩, oT, ?_, ?_⟩
  · intro y hy hw
    have hφ : φ y = 0 := (show y ∈ Z ↔ φ y = 0 from hU hw.1.2).mp hy
    have eq : s (π y) = e y := congrArg (fun v => (π y, v)) hφ.symm
    have hleft : e.symm (s (π y)) = y := by rw [eq, e.left_inv hw.1.1]
    refine ⟨?_, hleft⟩
    change s (π y) ∈ (e.target ∩ e.symm ⁻¹' U) ∩ N
    rw [eq]
    refine ⟨⟨e.map_source hw.1.1, ?_⟩, hw.2⟩
    change e.symm (e y) ∈ U
    rw [e.left_inv hw.1.1]
    exact hw.1.2
  · intro t ht
    have ht' : s t ∈ (e.target ∩ e.symm ⁻¹' U) ∩ N := ht
    have hright : f (e.symm (s t)) = s t := e.right_inv ht'.1.1
    have hφ : φ (e.symm (s t)) = 0 := congrArg Prod.snd hright
    have hZ : e.symm (s t) ∈ Z :=
      (show e.symm (s t) ∈ Z ↔ φ (e.symm (s t)) = 0 from hU ht'.1.2).mpr hφ
    have hW : e.symm (s t) ∈ W := by
      refine ⟨⟨e.map_target ht'.1.1, ht'.1.2⟩, ?_⟩
      change f (e.symm (s t)) ∈ N
      rw [hright]
      exact ht'.2
    have hsmooth : ContDiffAt ℂ ω e.symm (s t) := hN ht'.2
    exact ⟨hZ, hW, congrArg Prod.fst hright,
      (hsmooth.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).comp t hs.contDiffAt⟩

end QHD.StacksBridge.Analytification
