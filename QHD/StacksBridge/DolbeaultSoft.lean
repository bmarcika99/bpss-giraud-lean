import QHD.StacksBridge.DolbeaultSheaves
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-! # Softness of the smooth coefficient sheaves -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open CategoryTheory TopologicalSpace Opposite IsManifold Filter Set
open scoped Manifold ContDiff Topology

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]

theorem real_surface [IsManifold 𝓘(ℂ, CPlane) ∞ V] :
    IsManifold 𝓘(ℝ, CPlane) ∞ V where
  compatible := by
    intro i j hi hj
    have hc := (contDiffGroupoid ∞ 𝓘(ℂ, CPlane)).compatible hi hj
    let e := i.symm.trans j
    have h₁ : ContDiffOn ℂ ∞ e (e.source ∩ range (id : CPlane → CPlane)) := hc.1
    have h₂ : ContDiffOn ℂ ∞ e.symm (e.target ∩ range (id : CPlane → CPlane)) := hc.2
    exact ⟨h₁.restrict_scalars ℝ, h₂.restrict_scalars ℝ⟩

theorem cutoff_in_chart [IsManifold 𝓘(ℝ, CPlane) ∞ V]
    {f : V → ℝ} (hf : ContMDiff 𝓘(ℝ, CPlane) 𝓘(ℝ, ℝ) ∞ f)
    {i x : V} (hi : x ∈ (surfaceChart i).source) :
    ContDiffAt ℝ ∞ (fun w => (f ((surfaceChart i).symm w) : ℂ)) (surfaceChart i x) := by
  have hc := (contMDiffAt_iff_source_of_mem_source
    (I := 𝓘(ℝ, CPlane)) (I' := 𝓘(ℝ, ℝ)) (n := ∞) (f := f) (x := i) (x' := x)
    hi).mp (hf x)
  have h : ContDiffWithinAt ℝ ∞ (fun w => f ((surfaceChart i).symm w))
      (range (id : CPlane → CPlane)) (surfaceChart i x) :=
    contMDiffWithinAt_iff_contDiffWithinAt.mp hc
  rw [range_id, contDiffWithinAt_univ] at h
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp _ h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E] {U : Opens V}

theorem extend_cutoff [IsManifold 𝓘(ℝ, CPlane) ∞ V] (S : SmoothLaw E)
    (a : smoothModule S U) (f : V → ℝ)
    (hf : ContMDiff 𝓘(ℝ, CPlane) 𝓘(ℝ, ℝ) ∞ f)
    (h₀ : ∀ᶠ x in 𝓝ˢ (U : Set V)ᶜ, f x = 0) :
    ∃ b : smoothModule S (⊤ : Opens V), ∀ (x : V) (hx : x ∈ U),
      b.val ⟨x,trivial⟩ = (f x : ℂ) • a.val ⟨x,hx⟩ := by
  classical
  let t : ↥(⊤ : Opens V) → E := fun y =>
    if h : y.val ∈ U then (f y.val : ℂ) • a.val ⟨y.val,h⟩ else 0
  refine ⟨⟨t, ?_⟩, fun x hx => dif_pos hx⟩
  intro i x _ hi
  by_cases hx : x ∈ U
  · apply ((cutoff_in_chart hf hi).smul (a.property i x hx hi)).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi hx] with z hz
    have hy : (surfaceChart i).symm z ∈ U := hz.2
    have ht : (surfaceChart i).symm z ∈ (⊤ : Opens V) := trivial
    change readSmooth S t i z = (f ((surfaceChart i).symm z) : ℂ) • readSmooth S a.val i z
    simp only [readSmooth, dif_pos ht, dif_pos hy, t, map_smul]
  · obtain ⟨W,hW,hsub,hw⟩ := mem_nhdsSet_iff_exists.mp
      (show {y | f y = 0} ∈ 𝓝ˢ (U : Set V)ᶜ from h₀)
    let D : Opens V := ⟨W,hW⟩
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi (show x ∈ D from hsub hx)] with z hz
    let y := (surfaceChart i).symm z
    have hy : y ∈ (⊤ : Opens V) := trivial
    have he : f y = 0 := hw hz.2
    have et : t ⟨y,hy⟩ = 0 := by
      by_cases h : y ∈ U
      · simp only [t, dif_pos h, he, Complex.ofReal_zero, zero_smul]
      · exact dif_neg h
    have hs : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
    have ey : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
    change readSmooth S t i z = 0
    calc
      readSmooth S t i z = readSmooth S t i (surfaceChart i y) :=
        congrArg (readSmooth S t i) ey.symm
      _ = S.pull (chartJac i y y) (t ⟨y,hy⟩) := readSmooth_at S t hs hy
      _ = 0 := by rw [et, map_zero]

theorem smooth_soft (X : TopCat.{0}) [ChartedSpace CPlane X]
    [IsManifold 𝓘(ℂ, CPlane) ∞ X] [CompactSpace X] [T2Space X] (S : SmoothLaw E) :
    Stacks.Topology.IsSoft (smoothSheaf X S) := by
  letI : IsManifold 𝓘(ℝ, CPlane) ∞ X := real_surface
  intro K hK U hKU a
  have hd : Disjoint (U : Set X)ᶜ K := Set.disjoint_left.mpr fun _ hx hk => hx (hKU hk)
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,CPlane)
    U.isOpen.isClosed_compl hK hd (n := ⊤)
  obtain ⟨b,hb⟩ := extend_cutoff S (U := U) a f f.contMDiff h₀
  obtain ⟨W,hW,hsub,hw⟩ := mem_nhdsSet_iff_exists.mp
    (show {y | f y = 1} ∈ 𝓝ˢ K from h₁)
  let D : Opens X := U ⊓ ⟨W,hW⟩
  have k : D ≤ U := inf_le_left
  refine ⟨b,D,k,fun _ hx => ⟨hKU hx,hsub hx⟩,?_⟩
  change restrictSmooth S (show D ≤ ⊤ from le_top) b =
    restrictSmooth S k (show smoothModule S U from a)
  apply Subtype.ext
  funext y
  have he : f y.val = 1 := hw y.property.2
  exact (hb y.val (k y.property)).trans (by rw [he, Complex.ofReal_one, one_smul] <;> rfl)

end QHD.StacksBridge.HodgeComparison.Dolbeault
