import QHD.StacksBridge.DolbeaultSheaves
import QHD.StacksBridge.DolbeaultPrimitives

/-! # Exactness of the augmented complex on a complex surface -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Filter Set IsManifold
open scoped Manifold ContDiff Topology

attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F]

section Local
variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  [IsManifold 𝓘(ℂ, CPlane) ∞ V] {U : Opens V} {x : V}
  {S : SmoothLaw E} {T : SmoothLaw F}

theorem smooth_near (a : smoothModule S U) (hx : x ∈ U) :
    ∀ᶠ z in 𝓝 (surfaceChart x x), ContDiffAt ℝ ∞ (readSmooth S a.val x) z := by
  filter_upwards [chartDomain_near (mem_chart_source CPlane x) hx] with z hz
  exact (readSmooth_smooth S a x).contDiffAt ((chartDomain_open x U).mem_nhds hz)

theorem lift_germ (d : SmoothOperator S T) (a : smoothModule T U) (hx : x ∈ U)
    (f : CPlane → E) (hf : ContDiff ℝ ∞ f)
    (he : d.run f =ᶠ[𝓝 (surfaceChart x x)] readSmooth T a.val x) :
    ∃ (D : Opens V) (k : D ≤ U), x ∈ D ∧
      ∃ b : smoothModule S D, smoothDifferential d D b = restrictSmooth T k a := by
  obtain ⟨W, hw, ho, hp⟩ := mem_nhds_iff.mp
    (show {z | d.run f z = readSmooth T a.val x z} ∈ 𝓝 (surfaceChart x x) from he)
  let N : Opens V := ⟨(surfaceChart x).source ∩ surfaceChart x ⁻¹' W,
    (surfaceChart x).isOpen_inter_preimage ho⟩
  let D := U ⊓ N
  have hd : D ≤ U := inf_le_left
  have hs : ∀ y ∈ D, y ∈ (surfaceChart x).source := fun _ hy => hy.2.1
  refine ⟨D,hd,⟨hx,mem_chart_source CPlane x,hp⟩,?_⟩
  exact lift_smooth_primitive d a hd hs f (fun _ _ => hf.contDiffAt) (fun _ hy => hw hy.2.2)

variable [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] {R : FormLaw E}

theorem closed_holomorphic (hR : Regular R) (a : smoothModule (law0 hR) U)
    (h : smoothDifferential (firstOp hR) U a = 0) : a.val ∈ formModule R U := by
  intro i x hx hi
  have hs := readSmooth_smooth (law0 hR) a i
  have hc : ContDiffOn ℂ ∞ (readSmooth (law0 hR) a.val i) (chartDomain i U) :=
    kernel_holomorphic (chartDomain_open i U)
      (fun z hz => hs.contDiffAt ((chartDomain_open i U).mem_nhds hz))
      (smooth_chart_closed (firstOp hR) h i)
  exact hc.contDiffAt (chartDomain_near hi hx)

end Local

variable (V : TopCat.{0}) [ChartedSpace CPlane V] [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] {R : FormLaw E}

theorem exact_at_zero (hR : Regular R) :
    LocallyExact (augment V hR) (differential V (firstOp hR)) := by
  intro U a ha x hx
  let t : smoothModule (law0 hR) U := a
  have ht : smoothDifferential (firstOp hR) U t = 0 := ha
  let b : formModule R U := ⟨t.val, closed_holomorphic hR t ht⟩
  exact ⟨U, le_rfl, hx, b, rfl⟩

variable [CompleteSpace E]

theorem exact_at_one (hR : Regular R) :
    LocallyExact (differential V (firstOp hR)) (differential V (lastOp hR)) := by
  intro U a ha x hx
  let t : smoothModule (law1 hR) U := a
  have ht : smoothDifferential (lastOp hR) U t = 0 := ha
  have hc : ∀ᶠ z in 𝓝 (surfaceChart x x), curl (readSmooth (law1 hR) t.val x) z = 0 :=
    Filter.eventually_of_mem (chartDomain_near (mem_chart_source CPlane x) hx)
      (smooth_chart_closed (lastOp hR) ht x)
  obtain ⟨f, hf, he⟩ := primitive_one (smooth_near t hx) hc
  exact lift_germ (firstOp hR) t hx f hf he

theorem epi_at_two (hR : Regular R) : Epi (differential V (lastOp hR)) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi (X := V) (C := AddCommGrpCat.{0})
    (differential V (lastOp hR))).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U a x hx
  let t : smoothModule (law2 hR) U := a
  obtain ⟨f,hf,he⟩ := primitive_two (smooth_near t hx)
  obtain ⟨D,k,hxD,b,hb⟩ := lift_germ (lastOp hR) t hx f hf he
  exact ⟨D,k,⟨b,hb⟩,hxD⟩

end QHD.StacksBridge.HodgeComparison.Dolbeault
