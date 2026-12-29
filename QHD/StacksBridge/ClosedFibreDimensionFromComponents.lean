import QHD.StacksBridge.ComponentSupports
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Dimension.Basic
import StacksFrontier.Topology.Dimension.LocalDimensionComponents

/-! # The closed-fibre dimension from the exceptional Cartier components

If the exceptional Cartier components exhaust the closed fibre, then that
fibre is a finite closed union of embedded projective lines. Its dimension
is therefore at most one.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open Stacks.ProjectiveCohomology

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

universe u v

namespace QHD.StacksBridge

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {M : QHD.Numerical.Intersection ι}
variable {K A : Type u} [Field K] [CommRing A] [IsLocalRing A]
variable {X : Scheme.{u}} {ρ : K →+* A}
variable {f : X ⟶ Spec (.of A)}
variable {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- The support of a finite product of ideal sheaves is the union of the
supports of its factors. -/
theorem support_product_eq_iUnion (E : ι → X.IdealSheafData) :
    ((∏ i, E i).support : Set X) = ⋃ i, ((E i).support : Set X) := by
  classical
  have hprod (s : Finset ι) :
      ((∏ i ∈ s, E i).support : Set X) = ⋃ i ∈ s, ((E i).support : Set X) := by
    induction s using Finset.induction_on with
    | empty => simp [Scheme.IdealSheafData.one_eq_top]
    | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul,
          TopologicalSpace.Closeds.coe_sup, ih, Finset.set_biUnion_insert]
  simpa using hprod Finset.univ

/-- If the product support is the closed fibre, each exceptional component
is contained in that fibre. -/
theorem support_subset_closed_fibre_of_support
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A}) (i : ι) :
    ((E i).support : Set X) ⊆ f ⁻¹' {IsLocalRing.closedPoint A} := by
  rw [← h_support]
  exact support_subset_product E i

/-- The part of the closed fibre supported on the `i`-th Cartier component. -/
def fibreComponentSupport (i : ι) : Set (closedFibre f) :=
  (closedFibreι f) ⁻¹' ((E i).support : Set X)

/-- Lift a point of the embedded projective line to the actual closed fibre. -/
noncomputable def componentLift
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (i : ι) (x : pLine K) : closedFibre f :=
  (f.fiberHomeo (IsLocalRing.closedPoint A)).symm
    ⟨(Y i).j x,
      support_subset_closed_fibre_of_support (f := f) (E := E) h_support i
        (by rw [D.support_range i]; exact ⟨x, rfl⟩)⟩

@[simp]
theorem componentLift_fiberι
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (i : ι) (x : pLine K) :
    closedFibreι f (componentLift (f := f) (E := E) D h_support i x) = (Y i).j x := by
  exact f.fiberι_fiberHomeo_symm _ _

theorem fibreComponentSupport_eq_range
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (i : ι) :
    fibreComponentSupport (f := f) (E := E) i =
      Set.range (componentLift (f := f) (E := E) D h_support i) := by
  ext z
  constructor
  · intro hz
    change closedFibreι f z ∈ ((E i).support : Set X) at hz
    rw [D.support_range i] at hz
    obtain ⟨x, hx⟩ := hz
    refine ⟨x, ?_⟩
    apply (f.fiberHomeo (IsLocalRing.closedPoint A)).injective
    apply Subtype.ext
    simpa only [Scheme.Hom.fiberHomeo_apply, componentLift_fiberι] using hx
  · rintro ⟨x, rfl⟩
    change closedFibreι f
      (componentLift (f := f) (E := E) D h_support i x) ∈ ((E i).support : Set X)
    rw [componentLift_fiberι, D.support_range i]
    exact ⟨x, rfl⟩

private theorem pLine_topologicalKrullDim (K : Type u) [Field K] :
    topologicalKrullDim (pLine K) = ((1 : ℕ) : WithBot ℕ∞) := by
  simpa only [pLine, Stacks.ProjectiveCohomology.polyGrading] using
    (Stacks.ProjectiveSpace.topologicalKrullDim_proj_fin K (r := 2) (by omega))

private theorem componentLift_isEmbedding
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (i : ι) :
    Topology.IsEmbedding (componentLift (f := f) (E := E) D h_support i) := by
  letI : IsClosedImmersion (Y i).j := (Y i).closed
  let g : pLine K → (f ⁻¹' {(IsLocalRing.closedPoint A : Spec (.of A))} : Set X) :=
    fun x => ⟨(Y i).j x,
      support_subset_closed_fibre_of_support (f := f) (E := E) h_support i
        (by rw [D.support_range i]; exact ⟨x, rfl⟩)⟩
  have hg : Topology.IsEmbedding g := by
    apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    change Topology.IsEmbedding
      (fun x : pLine K => (TopCat.Hom.hom (Y i).j.base) x)
    exact (Y i).j.isEmbedding
  change Topology.IsEmbedding
    ((f.fiberHomeo (IsLocalRing.closedPoint A)).symm ∘ g)
  exact (f.fiberHomeo (IsLocalRing.closedPoint A)).symm.isEmbedding.comp hg

private theorem componentLift_range_dim_le_one
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (i : ι) :
    topologicalKrullDim
      (Set.range (componentLift (f := f) (E := E) D h_support i)) ≤
      ((1 : ℕ) : WithBot ℕ∞) := by
  let e : pLine K ≃ₜ
      Set.range (componentLift (f := f) (E := E) D h_support i) :=
    (componentLift_isEmbedding (f := f) (E := E) D h_support i).toHomeomorph
  calc
    topologicalKrullDim
        (Set.range (componentLift (f := f) (E := E) D h_support i)) =
        topologicalKrullDim (pLine K) :=
      (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm
    _ = ((1 : ℕ) : WithBot ℕ∞) := pLine_topologicalKrullDim K
    _ ≤ ((1 : ℕ) : WithBot ℕ∞) := le_rfl

/-- If the exceptional Cartier components exhaust the closed fibre, then
the closed fibre is a finite closed union of projective lines and has
Krull dimension at most one. -/
theorem closed_fibre_dim_le_one_of_exceptional_support
    (D : CartierConfiguration Y E M)
    (h_support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A}) :
    topologicalKrullDim (closedFibre f) ≤ ((1 : ℕ) : WithBot ℕ∞) := by
  classical
  let pieces : Set (Set (closedFibre f)) :=
    Set.range (fun i : ι =>
      Set.range (componentLift (f := f) (E := E) D h_support i))
  have hfin : pieces.Finite := Set.finite_range _
  have hclosed : ∀ C ∈ pieces, IsClosed C := by
    rintro C ⟨i, rfl⟩
    change IsClosed (Set.range (componentLift (f := f) (E := E) D h_support i))
    rw [← fibreComponentSupport_eq_range (f := f) (E := E) D h_support i]
    exact (E i).support.isClosed.preimage (closedFibreι f).continuous
  have hcover : ∀ z : closedFibre f, ∃ C ∈ pieces, z ∈ C := by
    intro z
    have hzbase : closedFibreι f z ∈
        f.base ⁻¹' {(IsLocalRing.closedPoint A : Spec (.of A))} := by
      change closedFibreι f z ∈
        f ⁻¹' {(IsLocalRing.closedPoint A : Spec (.of A))}
      exact (f.fiberHomeo (IsLocalRing.closedPoint A) z).property
    have hzprod : closedFibreι f z ∈ ((∏ i, E i).support : Set X) := by
      rw [h_support]
      exact hzbase
    rw [support_product_eq_iUnion E] at hzprod
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hzprod
    refine ⟨Set.range (componentLift (f := f) (E := E) D h_support i),
      ⟨i, rfl⟩, ?_⟩
    rw [← fibreComponentSupport_eq_range (f := f) (E := E) D h_support i]
    exact hi
  have hdim : ∀ C ∈ pieces,
      topologicalKrullDim C ≤ ((1 : ℕ) : WithBot ℕ∞) := by
    rintro C ⟨i, rfl⟩
    exact componentLift_range_dim_le_one (f := f) (E := E) D h_support i
  exact topologicalKrullDim_le_of_finite_isClosed_cover hfin hclosed hcover hdim

end QHD.StacksBridge
