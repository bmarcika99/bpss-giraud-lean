import QHD.StacksBridge.TraceInterpolation
import QHD.StacksBridge.ResolutionNormality
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization
import Mathlib.RingTheory.Filtration

/-! # Integrality from a connected configuration of Cartier lines

At each point of a line its local equation is regular and generates a
prime ideal. Thus the local ring is a domain. Properness supplies such a
specialization for every point. A line lies in a unique irreducible
component of X and intersecting lines lie in the same one.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology
open Stacks.Divisors Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical OpenCech

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

/-- An annihilator contained in (s) is divisible by every power of s.
Primality makes this applicable to one factor in a zero product. -/
theorem domain_of_regular_prime {R : Type*} [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] (s : R) (reg : IsRegular s) (prime : (Ideal.span {s}).IsPrime) :
    IsDomain R := by
  let I := Ideal.span {s}
  have vanish (b : R) (sub : ∀ a : R, a * b = 0 → a ∈ I) :
      ∀ a : R, a * b = 0 → a = 0 := by
    have powers (n : ℕ) : ∀ a : R, a * b = 0 → a ∈ I ^ n := by
      induction n with
      | zero =>
        intro a _
        rw [pow_zero,Ideal.one_eq_top]
        exact Submodule.mem_top
      | succ n ih =>
        intro a ha
        obtain ⟨d,rfl⟩ := Ideal.mem_span_singleton.mp (sub a ha)
        have hd : d * b = 0 := reg.left
          (show s * (d * b) = s * 0 by rw [← mul_assoc,ha,mul_zero])
        rw [pow_succ']
        exact Ideal.mul_mem_mul (show s ∈ I from Ideal.mem_span_singleton.mpr (dvd_refl _))
          (ih d hd)
    intro a ha
    have h : a ∈ ⨅ n : ℕ, I ^ n := Ideal.mem_iInf.mpr fun n => powers n a ha
    rw [Ideal.iInf_pow_eq_bot_of_isLocalRing I prime.ne_top] at h
    simpa using h
  refine (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr ⟨?_,inferInstance⟩
  constructor
  intro a b hab
  by_cases hb : b = 0
  · exact Or.inr hb
  left
  refine vanish b ?_ a hab
  intro t ht
  by_contra hn
  have div (c : R) (hc : c * t = 0) : c ∈ I :=
    (prime.mem_or_mem (show c * t ∈ I by rw [hc]; exact I.zero_mem)).resolve_right hn
  exact hb (vanish t div b (by rw [mul_comm,ht]))

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

/-- Localize the prime ideal of a nonempty open of the embedded line. -/
theorem CartierConfiguration.domain_on_line [IsLocallyNoetherian X]
    (D : CartierConfiguration Y E M) {i : ι} {y : X} (hy : y ∈ (E i).support) :
    IsDomain (X.presheaf.stalk y) := by
  obtain ⟨U,hu,hyU,s,reg,he⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor (E i) (D.cartier i) y
  let V : X.affineOpens := ⟨U,hu⟩
  let a : U := ⟨y,hyU⟩
  let q := (hu.primeIdealOf a).asIdeal
  letI : q.IsPrime := (hu.primeIdealOf a).isPrime
  have le : (E i).ideal V ≤ q := (CodimOne.support_iff (E i) V a).mp hy
  have hp : ((E i).ideal V).IsPrime := by
    letI : IsClosedImmersion (Y i).j := (Y i).closed
    letI : Nonempty ((Y i).j ⁻¹ᵁ U) := by
      change y ∈ ((E i).support : Set X) at hy
      rw [D.support_range i] at hy
      obtain ⟨z,hz⟩ := hy
      exact ⟨⟨z,show (Y i).j z ∈ U by rw [hz]; exact hyU⟩⟩
    rw [← D.ideal i,(Y i).j.ker_apply]
    exact (PrimeSpectrum.comap ((Y i).j.app U).hom ⟨⊥,Ideal.isPrime_bot⟩).isPrime
  letI := X.presheaf.algebra_section_stalk a
  letI := hu.isLocalization_stalk a
  have hd : Disjoint (q.primeCompl : Set Γ(X,U)) ((E i).ideal V : Set Γ(X,U)) :=
    Set.disjoint_left.mpr fun t hq hi => (show t ∉ q from hq) (le hi)
  have h := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl
    (X.presheaf.stalk a.val) _ hp hd
  have eq : (E i).ideal V = Ideal.span {s} := he
  rw [eq,Ideal.map_span,Set.image_singleton] at h
  have hr : IsRegular (algebraMap Γ(X,U) (X.presheaf.stalk a.val) s) :=
    isRegular_iff_mem_nonZeroDivisors.mpr (germ_mem_nonZeroDivisors hu reg y hyU)
  exact domain_of_regular_prime _ hr h

/-- The irreducible closure of the image of the local spectrum contains
every irreducible component through the point. -/
theorem component_unique_at_domain (y : X) [IsDomain (X.presheaf.stalk y)]
    {C D : Set X} (hc : C ∈ irreducibleComponents X) (hd : D ∈ irreducibleComponents X)
    (hy : y ∈ C) (hy' : y ∈ D) : C = D := by
  let S := closure (Set.range (X.fromSpecStalk y))
  have irr : IsIrreducible S := by
    unfold S
    rw [← Set.image_univ]
    exact ((IrreducibleSpace.isIrreducible_univ (Spec (X.presheaf.stalk y) : Type u)).image _
      (X.fromSpecStalk y).continuous.continuousOn).closure
  have sub (T : Set X) (ht : T ∈ irreducibleComponents X) (h : y ∈ T) : T ⊆ S := by
    have g := ht.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents T ht)
    have mem : ht.1.genericPoint ∈ Set.range (X.fromSpecStalk y) := by
      rw [Scheme.range_fromSpecStalk]
      exact g.specializes h
    rw [← g.def]
    exact closure_mono (Set.singleton_subset_iff.mpr mem)
  have c := sub C hc hy
  have d := sub D hd hy'
  exact Set.Subset.antisymm (c.trans (hd.2 irr d)) (d.trans (hc.2 irr c))

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

theorem ExceptionalFamily.stalk_domain (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M) (x : X) : IsDomain (X.presheaf.stalk x) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨y,i,g,hy⟩ := specializes_to_component r x
  letI : IsDomain (X.presheaf.stalk y) := D.domain_on_line hy
  letI : Algebra (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    (X.presheaf.stalkSpecializes g).hom.toAlgebra
  letI : IsLocalization.AtPrime (X.presheaf.stalk x)
      ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)) :=
    Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes g
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (X.presheaf.stalk x)
    (M := ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)).primeCompl)
    (Ideal.primeCompl_le_nonZeroDivisors _)

/-- The graph connects all lines in one ambient component. Every point
specializes to this component at a point lying on no other component. -/
theorem ExceptionalFamily.integral_of_connected [Nonempty ι] (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M) (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) :
    IsIntegral X := by
  classical
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have pieces (i : ι) : ∃ Z ∈ irreducibleComponents X, ((E i).support : Set X) ⊆ Z := by
    apply exists_mem_irreducibleComponents_subset_of_isIrreducible
    rw [D.support_range i,← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ (pLine K : Type u)).image _
      (Y i).j.continuous.continuousOn
  choose Z hz sub using pieces
  obtain ⟨k⟩ := (inferInstance : Nonempty ι)
  let S := Finset.univ.filter (fun i => Z i = Z k)
  have hs : S.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have hall : S = Finset.univ := by
    by_contra hn
    obtain ⟨i,hi,j,hj,e⟩ := conn S hs hn
    have ne : i ≠ j := fun h => hj (h ▸ hi)
    obtain ⟨y,yi,yj⟩ := CartierTrace.edge_point r D neg (i := i) (j := j) ⟨ne,e⟩
    letI : IsDomain (X.presheaf.stalk y) := D.domain_on_line yi
    have eq := component_unique_at_domain y (hz j) (hz i) (sub j yj) (sub i yi)
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.trans (Finset.mem_filter.mp hi).2⟩)
  have hu : Z k = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro x
    obtain ⟨y,i,g,hy⟩ := specializes_to_component r x
    letI : IsDomain (X.presheaf.stalk y) := D.domain_on_line hy
    have hxy : y ∈ irreducibleComponent x :=
      g.mem_closed isClosed_irreducibleComponent mem_irreducibleComponent
    have eq := component_unique_at_domain y (irreducibleComponent_mem_irreducibleComponents x)
      (hz i) hxy (sub i hy)
    have hi : i ∈ S := by rw [hall]; exact Finset.mem_univ _
    have hik : Z i = Z k := (Finset.mem_filter.mp hi).2
    rw [← hik,← eq]
    exact mem_irreducibleComponent
  have hirr : IsIrreducible (Set.univ : Set X) := by
    rw [← hu]
    exact (hz k).1
  letI : IrreducibleSpace X := (irreducibleSpace_def X).mpr hirr
  letI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    letI : IsDomain (X.presheaf.stalk x) := r.stalk_domain D x
    exact isReduced_of_noZeroDivisors
  letI : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

end QHD.StacksBridge
