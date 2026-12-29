import QHD.StacksBridge.ComponentSupports
import QHD.StacksBridge.LinePatches

/-! # The finite locus that the special charts must retain

This module constructs a genuine two-affine cover containing all the
crossings on both charts, and chooses two distinct unused affine
coordinates on each component over an infinite field. The latter are
candidates for the two omitted points of the eventual standard charts.

It deliberately does not identify an arbitrary affine trace with A1.
The next geometric step must construct affines whose traces are the
*entire* complements of the chosen points, and transport the line
parametrizations accordingly.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u v

namespace QHD.StacksBridge
open QHD.Numerical OpenCech

attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- The actual pairwise crossing locus, with the diagonal omitted. -/
def crossingLocus (E : ι → X.IdealSheafData) : Set X :=
  {x | ∃ i j, i ≠ j ∧ x ∈ (E i).support ∧ x ∈ (E j).support}

theorem containsCrossings_iff (U : X.Opens) :
    ContainsCrossings E U ↔ crossingLocus E ⊆ (U : Set X) := by
  constructor
  · rintro h x ⟨i,j,ne,hi,hj⟩
    exact h i j ne x hi hj
  · intro h i j ne x hi hj
    exact h ⟨i,j,ne,hi,hj⟩

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

namespace ExceptionalFamily

variable (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)

include r D in
theorem finite_crossingLocus (neg : ∀ i, M.entry i i ≤ -2) : (crossingLocus E).Finite := by
  classical
  let S (i j : ι) : Set X :=
    if i = j then ∅ else ((E i).support : Set X) ∩ ((E j).support : Set X)
  have hf (i j : ι) : (S i j).Finite := by
    by_cases h : i = j
    · simp [S,h]
    · simpa [S,h] using r.finite_intersection D neg h
  have hfin : (⋃ i, ⋃ j, S i j).Finite :=
    Set.finite_iUnion (fun i => Set.finite_iUnion (hf i))
  apply hfin.subset
  rintro x ⟨i,j,ne,hi,hj⟩
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,by
    simp only [S,if_neg ne,Set.mem_inter_iff]
    exact ⟨hi,hj⟩⟩⟩

include r in
theorem crossingLocus_in_fibre : crossingLocus E ⊆ f ⁻¹' {IsLocalRing.closedPoint A} := by
  rintro x ⟨i,j,ne,hi,hj⟩
  exact r.support_subset_closed_fibre i hi

include r D in
/-- Both affine opens can be chosen to contain every crossing. This is
strictly weaker than the standard line trace requirement. -/
theorem exists_cover_containing_crossings (neg : ∀ i, M.entry i i ≤ -2) :
    ∃ V : Cover X, ContainsCrossings E V.U ∧ ContainsCrossings E V.V := by
  obtain ⟨U,V,hU,hV,hcov,hleft,hright⟩ :=
    exists_two_affine_projective_resolution_cover_retaining f r.proj r.closed
      (crossingLocus E) (r.finite_crossingLocus D neg) r.crossingLocus_in_fibre
  exact ⟨⟨U,V,hU,hV,hcov⟩, (containsCrossings_iff U).mpr hleft,
    (containsCrossings_iff V).mpr hright⟩

/-- The affine evaluation points on any given component are injective. -/
theorem component_eval_injective (i : ι) :
    Function.Injective (fun c : K => (Y i).j (pLine_evalPoint K c)) := by
  letI : IsClosedImmersion (Y i).j := (Y i).closed
  exact (Y i).j.isClosedEmbedding.injective.comp (pLine_evalPoint_injective K)

/-- An infinite field supplies two distinct affine coordinates on every
component avoiding any specified finite locus of the ambient resolution. -/
theorem exists_two_unused_coordinates [Infinite K] (S : Set X) (hS : S.Finite) (i : ι) :
    ∃ c d : K, c ≠ d ∧ (Y i).j (pLine_evalPoint K c) ∉ S ∧
      (Y i).j (pLine_evalPoint K d) ∉ S := by
  classical
  let g : K → X := fun c => (Y i).j (pLine_evalPoint K c)
  have hg : Function.Injective g := component_eval_injective (Y := Y) i
  have hbad : (g ⁻¹' S).Finite := hS.preimage hg.injOn
  obtain ⟨c,hc⟩ := hbad.exists_notMem
  obtain ⟨d,hd⟩ := (hbad.insert c).exists_notMem
  refine ⟨c,d,?_,hc,?_⟩
  · intro e
    exact hd (Or.inl e.symm)
  · intro h
    exact hd (Or.inr h)

include r D in
/-- The potential marked points can be chosen away from the actual
crossing locus, not just from an assumed graph incidence relation. -/
theorem exists_crossing_free_coordinates [Infinite K]
    (neg : ∀ i, M.entry i i ≤ -2) :
    ∃ c d : ι → K, (∀ i, c i ≠ d i) ∧
      (∀ i, (Y i).j (pLine_evalPoint K (c i)) ∉ crossingLocus E) ∧
      (∀ i, (Y i).j (pLine_evalPoint K (d i)) ∉ crossingLocus E) := by
  classical
  choose c d hcd hc hd using fun i => exists_two_unused_coordinates (Y := Y)
    (crossingLocus E) (r.finite_crossingLocus D neg) i
  exact ⟨c,d,hcd,hc,hd⟩


/-- The product support is the union of the individual supports. -/
private theorem component_of_product (x : X) (hx : x ∈ (∏ i, E i).support) :
    ∃ i, x ∈ (E i).support := by
  suffices h : ∀ s : Finset ι, x ∈ (∏ i ∈ s, E i).support → ∃ i, x ∈ (E i).support from
    h Finset.univ hx
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.support_top]
    exact fun h => False.elim h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Scheme.IdealSheafData.support_mul]
    intro h
    exact Or.elim h (fun u => ⟨i,u⟩) ih

include r D in
/-- Once the two affine traces on each line are prescribed, there is no
additional global covering requirement: properness over the local base
and the support of the closed fibre imply that they cover X. -/
theorem exists_lineOpens_of_affine_traces (U V : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hleft : ∀ i, (Y i).j ⁻¹ᵁ U = LineCoordinates.chart K 0)
    (hright : ∀ i, (Y i).j ⁻¹ᵁ V = LineCoordinates.chart K 1)
    (hcross : ContainsCrossings E U) :
    ∃ W : Cover X, LineOpens Y E W ∧ W.U = U ∧ W.V = V := by
  have hcov : U ⊔ V = ⊤ := by
    apply eq_top_of_contains_closed_fibre f
    intro z
    let x := closedFibreι f z
    have hx : x ∈ ((∏ i,E i).support : Set X) := by
      rw [r.support]
      change x ∈ f ⁻¹' {IsLocalRing.closedPoint A}
      rw [← f.range_fiberι]
      exact ⟨z,rfl⟩
    obtain ⟨i,hi⟩ := component_of_product x hx
    change x ∈ ((E i).support : Set X) at hi
    rw [D.support_range i] at hi
    obtain ⟨p,hp⟩ := hi
    have hcharts : (⨆ k : Fin 2, LineCoordinates.chart K k) = ⊤ :=
      Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 1
    have hmem : p ∈ (⨆ k : Fin 2, LineCoordinates.chart K k) :=
      hcharts.ge (Set.mem_univ _)
    obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hmem
    change x ∈ U ∨ x ∈ V
    rw [← hp]
    fin_cases k
    · left
      change p ∈ (Y i).j ⁻¹ᵁ U
      rw [hleft i]
      exact hk
    · right
      change p ∈ (Y i).j ⁻¹ᵁ V
      rw [hright i]
      exact hk
  exact ⟨⟨U,V,hU,hV,hcov⟩,⟨hleft,hright,hcross⟩,rfl,rfl⟩

end ExceptionalFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.ExceptionalFamily.finite_crossingLocus
#print axioms QHD.StacksBridge.ExceptionalFamily.exists_cover_containing_crossings
#print axioms QHD.StacksBridge.ExceptionalFamily.exists_crossing_free_coordinates
#print axioms QHD.StacksBridge.ExceptionalFamily.exists_lineOpens_of_affine_traces
