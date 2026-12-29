import QHD.StacksBridge.ZeroComparison

/-! The injection on the zero block is uniquely characterized by
taking the normal coefficient on every component. No splitting of the
component normal sequence is chosen. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge.MarkedBranches
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι} {z : RCycle ι}
    {t : ComponentSequences E O S L}

variable (D : MarkedBranches ρ f M z t)

abbrev branchNormal (i : ZeroVertex M z) :=
  (fieldMap ρ f 0 (branchSequence t i).normal).comp (D.line.restrict i)

theorem normal_detect (w w' : zeroSections ρ f E M z O)
    (h : ∀ i, D.branchNormal i w = D.branchNormal i w') : w = w' := by
  apply D.line.detect
  intro i
  let c := branchSequence t i
  have hi : Function.Injective (fieldMap ρ f 0 c.normal) :=
    cycle_cohomology_h0_injective f (ShortComplex.mk c.normal c.tangent c.zero) c.exactness
  exact hi (h i)

variable [Algebra ℚ K] (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hc : M.CutConnected) (nodes : TwoNodes M) (forest : LeafPeelable M.Adjacent)

include hz simple hc nodes forest

theorem all_tangent_zero (x : zeroSections ρ f E M z S) : ∀ i, D.tau x i = 0 := by
  have hs : ∀ i j, M.Adjacent i j → M.entry i j = 1 := by
    intro i j h
    simpa only [offWeight,if_neg h.1] using simple i j h
  exact (D.coordinates hz simple hc nodes).vanish hs forest x

theorem lift_normal (x : zeroSections ρ f E M z S) :
    ∃ w : zeroSections ρ f E M z O, ∀ i, D.branchNormal i w = D.fields.restrict i x := by
  have van := D.all_tangent_zero hz simple hc nodes forest x
  have h : ∀ i : ZeroVertex M z, ∃ y,
      fieldMap ρ f 0 (branchSequence t i).normal y = D.fields.restrict i x := by
    intro i
    let c := branchSequence t i
    have e : LinearMap.range (fieldMap ρ f 0 c.normal) =
        LinearMap.ker (fieldMap ρ f 0 c.tangent) :=
      field_exact ρ f (ShortComplex.mk c.normal c.tangent c.zero) c.exactness 0
    refine LinearMap.mem_range.mp (show D.fields.restrict i x ∈
      LinearMap.range (fieldMap ρ f 0 c.normal) from ?_)
    rw [e,LinearMap.mem_ker]
    exact D.project hz simple x i (van i.val)
  choose y hy using h
  have h0 : ∀ i j : ZeroVertex M z, M.Adjacent i.val j.val → D.line.value i j (y i) = 0 :=
    fun i j e => D.crossing x i j e (y i) (hy i) (D.tangent_zero hz simple x j (van j.val))
  obtain ⟨w,hw⟩ := D.line.glue y (by
    intro i j e
    rw [h0 i j e,h0 j i (M.adjacent_symm e)] <;> rfl)
  refine ⟨w,fun i => ?_⟩
  change fieldMap ρ f 0 (branchSequence t i).normal (D.line.restrict i w) = _
  rw [hw]
  exact hy i

theorem conormal_injection :
    ∃! J : zeroSections ρ f E M z S →ₗ[K] zeroSections ρ f E M z O,
      Function.Injective J ∧ ∀ x i, D.branchNormal i (J x) = D.fields.restrict i x := by
  choose j hj using D.lift_normal hz simple hc nodes forest
  let J : zeroSections ρ f E M z S →ₗ[K] zeroSections ρ f E M z O :=
    { toFun := j
      map_add' := by
        intro x y
        apply D.normal_detect
        intro i
        simp only [hj,map_add]
      map_smul' := by
        intro c x
        apply D.normal_detect
        intro i
        change D.branchNormal i (j (c • x)) = D.branchNormal i (c • j x)
        simp only [hj,map_smul] }
  have he : ∀ x i, D.branchNormal i (J x) = D.fields.restrict i x := hj
  refine ⟨J,⟨?_,he⟩,?_⟩
  · intro x y hxy
    apply D.fields.detect
    intro i
    rw [← he,← he,hxy]
  · intro T ht
    apply LinearMap.ext
    intro x
    apply D.normal_detect
    intro i
    exact (ht.2 x i).trans (he x i).symm

end QHD.StacksBridge.MarkedBranches

#print axioms QHD.StacksBridge.MarkedBranches.all_tangent_zero
#print axioms QHD.StacksBridge.MarkedBranches.lift_normal
#print axioms QHD.StacksBridge.MarkedBranches.conormal_injection
