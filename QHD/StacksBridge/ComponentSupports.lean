import QHD.StacksBridge.CartierComponents
import QHD.StacksBridge.LineCoordinates
import QHD.StacksBridge.PrescribedAffineCover
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

/-! # Chart-independent exceptional component supports

Distinctness follows from reducedness and the numerical diagonal and
off-diagonal entries. The closed fibre has dimension at most one, so each
embedded projective line is an irreducible component of its underlying
topological space. Pairwise intersections are finite sets of closed points.
No standard ambient chart, equation, or SNC property is used here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u v

namespace QHD.StacksBridge
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

/-- A closed irreducible set with more than one point in a sober T0 space
of dimension at most one is an irreducible component. -/
theorem mem_irreducibleComponents_of_nonsingleton {Z : Type u} [TopologicalSpace Z]
    [T0Space Z] [QuasiSober Z] (hdim : topologicalKrullDim Z ≤ 1)
    {S : Set Z} (hS : IsClosed S) (hi : IsIrreducible S) (hn : ¬ S.Subsingleton) :
    S ∈ irreducibleComponents Z := by
  by_contra h
  have hc : ∀ C ∈ irreducibleComponents Z, ¬ C ⊆ S := by
    intro C hC hCS
    have he : S = C := Set.Subset.antisymm (hC.2 hi hCS) hCS
    exact h (he.symm ▸ hC)
  obtain ⟨x, hx⟩ := QuasiSober.sober hi hS
  have hclosed := Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
    hdim hS hc hx.mem
  have he : S = {x} := by rw [← hx.def, hclosed.closure_eq]
  apply hn
  rw [he]
  exact Set.subsingleton_singleton

/-- The first coordinate chart is affine. -/
theorem pLine_first_affine (K : Type u) [Field K] :
    IsAffineOpen (LineCoordinates.chart K 0) := by
  change IsAffineOpen (Proj.basicOpen (Stacks.ProjectiveCohomology.polyGrading K 1)
    (MvPolynomial.X (0 : Fin 2)))
  rw [← Proj.opensRange_awayι (Stacks.ProjectiveCohomology.polyGrading K 1)
    (MvPolynomial.X (0 : Fin 2))
    (Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 0) Nat.one_pos]
  exact isAffineOpen_opensRange _

/-- Evaluation on the standard affine coordinate of the line. -/
def pLine_evalRing (K : Type u) [Field K] (c : K) :
    Γ(pLine K,LineCoordinates.chart K 0) →+* K :=
  (Polynomial.evalRingHom c).comp (LineCoordinates.poly K 0).symm.toRingHom

/-- Evaluation after the chart isomorphism. Keep the polynomial computation
separate from simplification of the projective section ring. -/
private theorem pLine_evalRing_poly (K : Type u) [Field K] (d : K)
    (p : Polynomial K) :
    pLine_evalRing K d (LineCoordinates.poly K 0 p) = p.eval d := by
  change Polynomial.eval d ((LineCoordinates.poly K 0).symm
    (LineCoordinates.poly K 0 p)) = Polynomial.eval d p
  exact congrArg (Polynomial.eval d) ((LineCoordinates.poly K 0).symm_apply_apply p)

/-- The point with affine coordinate c. -/
def pLine_evalPoint (K : Type u) [Field K] (c : K) : pLine K :=
  (pLine_first_affine K).fromSpec
    (PrimeSpectrum.comap (pLine_evalRing K c) ⟨⊥, Ideal.isPrime_bot⟩)

theorem pLine_evalPoint_injective (K : Type u) [Field K] :
    Function.Injective (pLine_evalPoint K) := by
  intro c d h
  have he : PrimeSpectrum.comap (pLine_evalRing K c) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) =
      PrimeSpectrum.comap (pLine_evalRing K d) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K) :=
    (pLine_first_affine K).fromSpec.isOpenEmbedding.injective h
  let q := LineCoordinates.poly K 0 (Polynomial.X - Polynomial.C c)
  have hq (a : K) : pLine_evalRing K a q = a - c := by
    calc
      pLine_evalRing K a q = Polynomial.eval a (Polynomial.X - Polynomial.C c) :=
        pLine_evalRing_poly K a (Polynomial.X - Polynomial.C c)
      _ = a - c := by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hx : q ∈ (PrimeSpectrum.comap (pLine_evalRing K c)
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)).asIdeal := by
    change pLine_evalRing K c q ∈ (⊥ : Ideal K)
    rw [hq c, sub_self] <;> exact (⊥ : Ideal K).zero_mem
  have hy : q ∈ (PrimeSpectrum.comap (pLine_evalRing K d)
      (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum K)).asIdeal := he ▸ hx
  change pLine_evalRing K d q ∈ (⊥ : Ideal K) at hy
  rw [hq d] at hy
  have hz : d - c = 0 := (Submodule.mem_bot K).mp hy
  exact (sub_eq_zero.mp hz).symm

/-- Two points in the standard affine chart are enough to exclude a
zero-dimensional embedded projective line. -/
theorem pLine_two_points (K : Type u) [Field K] : ∃ x y : pLine K, x ≠ y :=
  ⟨pLine_evalPoint K 0, pLine_evalPoint K 1,
    fun e => zero_ne_one (pLine_evalPoint_injective K e)⟩

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

namespace EmbeddedLine

/-- The defining ideal of the embedded reduced line is radical. -/
theorem ker_radical (L : EmbeddedLine ρ f) : L.j.ker.radical = L.j.ker := by
  letI : IsClosedImmersion L.j := L.closed
  letI : AlgebraicGeometry.IsReduced (pLine K) := inferInstance
  apply Scheme.IdealSheafData.ext
  funext U
  rw [Scheme.IdealSheafData.radical_ideal, L.j.ker_apply]
  apply le_antisymm ?_ Ideal.le_radical
  intro t ht
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ht
  have hz : (L.j.app U.val).hom (t ^ n) = 0 := RingHom.mem_ker.mp hn
  rw [map_pow] at hz
  exact RingHom.mem_ker.mpr ((show IsNilpotent ((L.j.app U.val).hom t) from ⟨n,hz⟩).eq_zero)

/-- The support is exactly the image, not just its closure. -/
theorem ker_support_range (L : EmbeddedLine ρ f) :
    (L.j.ker.support : Set X) = Set.range L.j := by
  letI : IsClosedImmersion L.j := L.closed
  rw [L.j.support_ker, L.j.isClosedEmbedding.isClosed_range.closure_eq]

end EmbeddedLine

namespace CartierConfiguration

variable (D : CartierConfiguration Y E M)

open Stacks.Divisors in
private theorem class_congr {I J : X.IdealSheafData} (a : IsEffectiveCartierDivisor I)
    (b : IsEffectiveCartierDivisor J) (e : I = J) :
    @Stacks.Divisors.picardClass X I a = @Stacks.Divisors.picardClass X J b := by
  subst J
  rfl

include D in
/-- Distinct labels cannot define the same ideal. This argument uses the
global divisor classes, not the polynomial kernels of an affine chart. -/
theorem distinct_ideal (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    E i ≠ E j := by
  intro h
  have eq : divisorClasses E D.cartier j = divisorClasses E D.cartier i :=
    class_congr (D.cartier j) (D.cartier i) h.symm
  have hm := congrArg (Y i).degree eq
  rw [D.matrix i j, D.matrix i i] at hm
  have ha := neg i
  have hb := M.offdiag i j ne
  omega

include D in
theorem support_range (i : ι) : ((E i).support : Set X) = Set.range (Y i).j := by
  rw [← D.ideal i]
  exact (Y i).ker_support_range

include D in
theorem distinct_support (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    ((E i).support : Set X) ≠ ((E j).support : Set X) := by
  intro h
  have h' : (E i).support = (E j).support := SetLike.coe_injective h
  have eq := congrArg Scheme.IdealSheafData.vanishingIdeal h'
  rw [Scheme.IdealSheafData.vanishingIdeal_support,
      Scheme.IdealSheafData.vanishingIdeal_support, ← D.ideal i, ← D.ideal j,
      (Y i).ker_radical, (Y j).ker_radical, D.ideal i, D.ideal j] at eq
  exact D.distinct_ideal neg ne eq

end CartierConfiguration

/-- Membership of each component in the support of the product ideal. -/
theorem support_subset_product (E : ι → X.IdealSheafData) (i : ι) :
    ((E i).support : Set X) ⊆ ((∏ j, E j).support : Set X) := by
  classical
  have h := Finset.prod_erase_mul (s := Finset.univ) (f := E) (Finset.mem_univ i)
  rw [← h, Scheme.IdealSheafData.support_mul]
  exact fun x hx => Or.inr hx

variable [IsLocalRing A]

abbrev closedFibre (f : X ⟶ Spec (.of A)) := f.fiber (IsLocalRing.closedPoint A)

abbrev closedFibreι (f : X ⟶ Spec (.of A)) := f.fiberι (IsLocalRing.closedPoint A)

namespace ExceptionalFamily

variable (r : ExceptionalFamily f E)

include r in
theorem support_subset_closed_fibre (i : ι) :
    ((E i).support : Set X) ⊆ f ⁻¹' {IsLocalRing.closedPoint A} := by
  change _ ⊆ f.base ⁻¹' {IsLocalRing.closedPoint A}
  rw [← r.support]
  exact support_subset_product E i

/-- The component's underlying closed subset, viewed in the actual fibre. -/
def fibreSupport (_r : ExceptionalFamily f E) (i : ι) : Set (closedFibre f) :=
  closedFibreι f ⁻¹' ((E i).support : Set X)

/-- Moving a component point into the actual fibre uses only its support. -/
def liftPoint (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M) (i : ι) (x : pLine K) : closedFibre f :=
  (f.fiberHomeo (IsLocalRing.closedPoint A)).symm
    ⟨(Y i).j x, r.support_subset_closed_fibre i (by rw [D.support_range i]; exact ⟨x,rfl⟩)⟩

theorem liftPoint_apply (D : CartierConfiguration Y E M) (i : ι) (x : pLine K) :
    closedFibreι f (r.liftPoint D i x) = (Y i).j x := by
  exact f.fiberι_fiberHomeo_symm _ _

theorem liftPoint_continuous (D : CartierConfiguration Y E M) (i : ι) :
    Continuous (r.liftPoint D i) := by
  unfold liftPoint
  exact (f.fiberHomeo (IsLocalRing.closedPoint A)).symm.continuous.comp
    ((Y i).j.continuous.subtype_mk _)

theorem fibreSupport_range (D : CartierConfiguration Y E M) (i : ι) :
    r.fibreSupport i = Set.range (r.liftPoint D i) := by
  ext z
  constructor
  · intro hz
    change closedFibreι f z ∈ ((E i).support : Set X) at hz
    rw [D.support_range i] at hz
    obtain ⟨x,hx⟩ := hz
    refine ⟨x, (closedFibreι f).isEmbedding.injective ?_⟩
    rw [r.liftPoint_apply D i x, hx]
  · rintro ⟨x,rfl⟩
    change closedFibreι f (r.liftPoint D i x) ∈ ((E i).support : Set X)
    rw [r.liftPoint_apply D i x, D.support_range i]
    exact ⟨x,rfl⟩

theorem image_fibreSupport (i : ι) :
    closedFibreι f '' r.fibreSupport i = ((E i).support : Set X) := by
  apply Set.Subset.antisymm
  · rintro x ⟨z,hz,rfl⟩
    exact hz
  · intro x hx
    have hr : x ∈ Set.range (closedFibreι f) := by
      rw [f.range_fiberι]
      exact r.support_subset_closed_fibre i hx
    obtain ⟨z,rfl⟩ := hr
    exact ⟨z,hx,rfl⟩

theorem fibreSupport_closed (i : ι) : IsClosed (r.fibreSupport i) :=
  (E i).support.isClosed.preimage (closedFibreι f).continuous

/-- Each labelled curve is a genuine irreducible component of the fibre. -/
theorem fibreSupport_component (D : CartierConfiguration Y E M) (i : ι) :
    r.fibreSupport i ∈ irreducibleComponents (closedFibre f : Type u) := by
  have hi : IsIrreducible (r.fibreSupport i) := by
    rw [r.fibreSupport_range D i, ← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (pLine K : Type u)).image _
      (r.liftPoint_continuous D i).continuousOn
  apply mem_irreducibleComponents_of_nonsingleton r.closed (r.fibreSupport_closed i) hi
  intro h
  obtain ⟨x,y,hxy⟩ := pLine_two_points K
  have hx : r.liftPoint D i x ∈ r.fibreSupport i := by
    rw [r.fibreSupport_range D i]; exact ⟨x,rfl⟩
  have hy : r.liftPoint D i y ∈ r.fibreSupport i := by
    rw [r.fibreSupport_range D i]; exact ⟨y,rfl⟩
  have e := congrArg (fun z : closedFibre f => closedFibreι f z) (h hx hy)
  rw [r.liftPoint_apply D i x, r.liftPoint_apply D i y] at e
  letI : IsClosedImmersion (Y i).j := (Y i).closed
  exact hxy ((Y i).j.isClosedEmbedding.injective e)

/-- Two distinct labelled curves are distinct fibre components. -/
theorem fibreSupport_distinct (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    r.fibreSupport i ≠ r.fibreSupport j := by
  intro h
  apply D.distinct_support neg ne
  rw [← r.image_fibreSupport i, ← r.image_fibreSupport j, h]

/-- Pairwise intersections cannot contain a whole fibre component. -/
theorem no_component_in_intersection (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    ∀ C ∈ irreducibleComponents (closedFibre f : Type u),
      ¬ C ⊆ r.fibreSupport i ∩ r.fibreSupport j := by
  intro C hC hsub
  have hi : C ⊆ r.fibreSupport i := fun x hx => (hsub hx).1
  have hj : C ⊆ r.fibreSupport j := fun x hx => (hsub hx).2
  have ei : C = r.fibreSupport i :=
    Set.Subset.antisymm hi (hC.2 (r.fibreSupport_component D i).1 hi)
  have ej : C = r.fibreSupport j :=
    Set.Subset.antisymm hj (hC.2 (r.fibreSupport_component D j).1 hj)
  exact r.fibreSupport_distinct D neg ne (ei.symm.trans ej)

variable [IsNoetherianRing A] [IsProper f]

include r in
/-- Finiteness of the actual set of crossings, independently of any
standard affine trace or reduced-intersection assertion. -/
theorem finite_intersection (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    (((E i).support : Set X) ∩ ((E j).support : Set X)).Finite := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := { }
  let e : (closedFibre f : Type u) ≃ₜ (f ⁻¹' {IsLocalRing.closedPoint A} : Set X) :=
    f.fiberHomeo (IsLocalRing.closedPoint A)
  have : NoetherianSpace (closedFibre f) :=
    (noetherianSpace_iff_of_homeomorph e).mpr (NoetherianSpace.set _)
  have hf : (r.fibreSupport i ∩ r.fibreSupport j).Finite :=
    Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset r.closed
      ((r.fibreSupport_closed i).inter (r.fibreSupport_closed j))
      (r.no_component_in_intersection D neg ne)
  apply (hf.image (closedFibreι f)).subset
  intro x hx
  have hr : x ∈ Set.range (closedFibreι f) := by
    rw [f.range_fiberι]
    exact r.support_subset_closed_fibre i hx.1
  obtain ⟨z,rfl⟩ := hr
  exact ⟨z,⟨hx.1,hx.2⟩,rfl⟩

end ExceptionalFamily
end QHD.StacksBridge

#print axioms QHD.StacksBridge.mem_irreducibleComponents_of_nonsingleton
#print axioms QHD.StacksBridge.pLine_evalPoint_injective
#print axioms QHD.StacksBridge.pLine_two_points
#print axioms QHD.StacksBridge.EmbeddedLine.ker_radical
#print axioms QHD.StacksBridge.CartierConfiguration.distinct_support
#print axioms QHD.StacksBridge.ExceptionalFamily.fibreSupport_component
#print axioms QHD.StacksBridge.ExceptionalFamily.finite_intersection
