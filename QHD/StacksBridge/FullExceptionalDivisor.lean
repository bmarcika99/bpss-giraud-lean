import QHD.StacksBridge.ExceptionalFamilyFromResolution
import QHD.StacksBridge.ReducedCartier
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Smooth

/-! # The full exceptional divisor of a projective resolution

Properness puts each embedded projective line in the special fibre. The
remaining geometric datum is that every generic point of that fibre lies
on a listed line. No reducedness of the scheme-theoretic fibre is needed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open Stacks.Divisors Stacks.AlgebraicGeometry.CoherenceCriteria
open Stacks.AlgebraicGeometry.ProjPolyChart (projToSpecCoeff)

universe u v

namespace QHD.StacksBridge
open QHD.Numerical OpenCech

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [IsLocalRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- The reduced induced structure on the closed fibre, as an ideal on X. -/
def reducedFibreIdeal (f : X ⟶ Spec (.of A)) : X.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨f ⁻¹' {IsLocalRing.closedPoint A},
      (IsLocalRing.isClosed_singleton_closedPoint A).preimage f.continuous⟩

/-- All closed points of the line map to the closed point of the local
base. They are dense because the line is of finite type over a field. -/
theorem EmbeddedLine.in_closed_fibre [IsProper f] (L : EmbeddedLine ρ f) :
    Set.range L.j ⊆ f ⁻¹' {IsLocalRing.closedPoint A} := by
  letI : IsClosedImmersion L.j := L.closed
  letI : Smooth (projToSpecCoeff K 1) :=
    Stacks.AlgebraicGeometry.ProjPolyChart.smooth_projToSpecCoeff K 1
  letI : JacobsonSpace (pLine K) := LocallyOfFiniteType.jacobsonSpace (projToSpecCoeff K 1)
  let S : Set (pLine K) := L.j ⁻¹' (f ⁻¹' {IsLocalRing.closedPoint A})
  have hs : IsClosed S :=
    ((IsLocalRing.isClosed_singleton_closedPoint A).preimage f.continuous).preimage L.j.continuous
  have sub : closedPoints (pLine K) ⊆ S := by
    intro x hx
    have hcx : IsClosed ({L.j x} : Set X) := by
      rw [← Set.image_singleton]
      exact L.j.isClosedMap _ (mem_closedPoints_iff.mp hx)
    have hc : IsClosed ({f (L.j x)} : Set (Spec (.of A))) := by
      rw [← Set.image_singleton]
      exact f.isClosedMap _ hcx
    have hm : IsLocalRing.closedPoint A ∈ closure ({f (L.j x)} : Set (Spec (.of A))) :=
      specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint (f (L.j x)))
    rw [hc.closure_eq] at hm
    change f (L.j x) = IsLocalRing.closedPoint A
    exact (Set.mem_singleton_iff.mp hm).symm
  have h := closure_minimal sub hs
  rw [closure_closedPoints] at h
  rintro _ ⟨x,rfl⟩
  exact h (Set.mem_univ x)

/-- A test on the generic points of the actual fibre, including any
zero-dimensional components. -/
def CoversFibreComponents (Y : ι → EmbeddedLine ρ f) : Prop :=
  ∀ z ∈ genericPoints (closedFibre f : Type u), ∃ i, closedFibreι f z ∈ Set.range (Y i).j

theorem CartierConfiguration.support_iff [IsProper f] (D : CartierConfiguration Y E M) :
    ((∏ i, E i).support : Set X) = f.base ⁻¹' {IsLocalRing.closedPoint A} ↔
      CoversFibreComponents Y := by
  constructor
  · intro h z _
    have hz : closedFibreι f z ∈ ((∏ i, E i).support : Set X) := by
      rw [h]
      exact (f.fiberHomeo (IsLocalRing.closedPoint A) z).property
    rw [support_product_eq_iUnion E] at hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact ⟨i,by rw [← D.support_range i]; exact hi⟩
  · intro full
    apply Set.Subset.antisymm
    · rw [support_product_eq_iUnion E]
      apply Set.iUnion_subset
      intro i
      rw [D.support_range i]
      exact (Y i).in_closed_fibre
    · let S := (closedFibreι f) ⁻¹' ((∏ i, E i).support : Set X)
      have hs : IsClosed S := (∏ i, E i).support.isClosed.preimage (closedFibreι f).continuous
      have sub : genericPoints (closedFibre f : Type u) ⊆ S := by
        intro z hz
        obtain ⟨i,hi⟩ := full z hz
        rw [← D.support_range i] at hi
        exact support_subset_product E i hi
      have h := closure_minimal sub hs
      rw [genericPoints.closure] at h
      intro x hx
      have hr : x ∈ Set.range (closedFibreι f) := by
        rw [f.range_fiberι]
        exact hx
      obtain ⟨z,rfl⟩ := hr
      exact h (Set.mem_univ z)

/-- The component ideals are determined by the embeddings. -/
abbrev lineIdeals (Y : ι → EmbeddedLine ρ f) (i : ι) : X.IdealSheafData := (Y i).j.ker

structure FullExceptionalDivisor (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) : Prop where
  cartier : ∀ i, IsEffectiveCartierDivisor (lineIdeals Y i)
  matrix : ∀ i j, (Y i).degree (divisorClasses (lineIdeals Y) cartier j) = M.entry i j
  complete : CoversFibreComponents Y

theorem FullExceptionalDivisor.configuration (H : FullExceptionalDivisor Y M) :
    CartierConfiguration Y (lineIdeals Y) M :=
  ⟨fun _ => rfl,H.cartier,H.matrix⟩

theorem FullExceptionalDivisor.of_cartier (D : CartierConfiguration Y E M)
    (full : CoversFibreComponents Y) : FullExceptionalDivisor Y M := by
  have h : lineIdeals Y = E := funext D.ideal
  have c : CartierConfiguration Y (lineIdeals Y) M := by rw [h]; exact D
  exact ⟨c.cartier,c.matrix,full⟩

theorem FullExceptionalDivisor.family (H : FullExceptionalDivisor Y M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A)) :
    ExceptionalFamily f (lineIdeals Y) := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  exact ExceptionalFamily.of_projective_resolution_components f _ proj iso
    (H.configuration.support_iff.mpr H.complete) H.configuration

namespace ExceptionalFamily

/-- The labels index the irreducible components bijectively. Distinctness
comes from the matrix and surjectivity from the generic points. -/
theorem components_bijective (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) :
    Function.Bijective (fun i : ι =>
      (⟨r.fibreSupport i,r.fibreSupport_component D i⟩ :
        irreducibleComponents (closedFibre f : Type u))) := by
  constructor
  · intro i j h
    by_contra ne
    exact r.fibreSupport_distinct D neg ne (congrArg Subtype.val h)
  · intro C
    let z := genericPoints.ofComponent C
    have hz : closedFibreι f z.val ∈ ((∏ i, E i).support : Set X) := by
      rw [r.support]
      exact (f.fiberHomeo (IsLocalRing.closedPoint A) z.val).property
    rw [support_product_eq_iUnion E] at hz
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    have hi' : z.val ∈ r.fibreSupport i := hi
    have sub : C.val ⊆ r.fibreSupport i := by
      rw [← (genericPoints.isGenericPoint_ofComponent C).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hi') (r.fibreSupport_closed i)
    exact ⟨i,Subtype.ext (Set.Subset.antisymm
      (C.property.2 (r.fibreSupport_component D i).1 sub) sub)⟩

/-- The product itself cuts out the reduced induced structure. The reverse
inclusion uses the reduced-cycle intersection calculation on each affine. -/
theorem reducedFibreIdeal_eq_product [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) : reducedFibreIdeal f = ∏ i, E i := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have eq : reducedFibreIdeal f = (∏ i, E i).radical := by
    rw [← Scheme.IdealSheafData.vanishingIdeal_support]
    unfold reducedFibreIdeal
    apply congrArg Scheme.IdealSheafData.vanishingIdeal
    apply SetLike.coe_injective
    exact r.support.symm
  have le (i : ι) : (∏ j, E j).radical ≤ E i := by
    have hi : (E i).support ≤ (∏ j, E j).support := support_subset_product E i
    have e := Scheme.IdealSheafData.vanishingIdeal_antimono hi
    rw [Scheme.IdealSheafData.vanishingIdeal_support,
      Scheme.IdealSheafData.vanishingIdeal_support, ← D.ideal i, (Y i).ker_radical] at e
    exact e.trans (D.ideal i).le
  rw [eq]
  refine le_antisymm ?_ (Scheme.IdealSheafData.le_radical _)
  intro U t ht
  have red : Forest.ReducedBlock (uniformCycle ι 1) := fun _ => Or.inr (by simp [uniformCycle])
  have base : t ∈ (integralCycleIdeal E 0).ideal U := by
    rw [integralCycleIdeal_zero,Scheme.IdealSheafData.one_eq_top]
    exact Submodule.mem_top
  have h := CartierTrace.reduced_membership r D neg U t red (B := 0) le_rfl base
    (fun i _ => by rw [zero_add,ideal_basis]; exact (le i U) ht)
  rwa [zero_add,uniform_ideal,pow_one] at h

theorem reducedFibreIdeal_cartier [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) : IsEffectiveCartierDivisor (reducedFibreIdeal f) := by
  obtain ⟨hc,_⟩ := Pluri.cycle_class D (uniformCycle ι 1) (uniform_nonneg 1)
  rw [uniform_ideal,pow_one] at hc
  rw [r.reducedFibreIdeal_eq_product D neg]
  exact hc

end ExceptionalFamily
end QHD.StacksBridge
