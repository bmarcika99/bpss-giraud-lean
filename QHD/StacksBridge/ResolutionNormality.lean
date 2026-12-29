import QHD.Algebra.PrincipalFibre
import QHD.StacksBridge.DivisorialAtlas
import QHD.StacksBridge.ResolutionCycles

/-! # Local factoriality of the resolution

The closure of each point meets the closed fibre. On either affine
chart through such a specialization, restriction to a component is a
surjection onto K[t] with principal kernel. Apply the algebraic criterion
at the original point in this same chart.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData} {V : Cover X}

set_option backward.isDefEq.respectTransparency false in
/-- Properness makes the closed fibre meet the closure of every point. -/
theorem specializes_to_component [IsLocalRing A] [IsProper f] (r : ExceptionalFamily f E)
    (x : X) : ∃ y : X, ∃ i, (x ⤳ y) ∧ y ∈ (E i).support := by
  have hc : IsClosed (f '' closure ({x} : Set X)) := f.isClosedMap _ isClosed_closure
  have hf : f x ∈ f '' closure ({x} : Set X) :=
    ⟨x, subset_closure (Set.mem_singleton x), rfl⟩
  have hm : IsLocalRing.closedPoint A ∈ f '' closure ({x} : Set X) :=
    (closure_minimal (Set.singleton_subset_iff.mpr hf) hc)
      (specializes_iff_mem_closure.mp (IsLocalRing.specializes_closedPoint (f x)))
  obtain ⟨y, hxy, hy⟩ := hm
  have h : y ∈ ((∏ i, E i).support : Set X) := by
    rw [r.support]
    change y ∈ f ⁻¹' {IsLocalRing.closedPoint A}
    exact Set.mem_singleton_iff.mpr hy
  have split : ∀ s : Finset ι, y ∈ (∏ i ∈ s, E i).support → ∃ i, y ∈ (E i).support := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, Scheme.IdealSheafData.support_top]
      exact fun he => False.elim he
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Scheme.IdealSheafData.support_mul]
      exact fun he => Or.elim he (fun u => ⟨i, u⟩) ih
  obtain ⟨i, hi⟩ := split Finset.univ h
  exact ⟨y, i, specializes_iff_mem_closure.mpr hxy, hi⟩

variable [IsIntegral X] [IsLocallyNoetherian X]

/-- One polynomial chart of one component suffices at all its generalizations. -/
theorem factorial_of_line {i : ι} (L : EmbeddedLine ρ f) (hL : L.j.ker = E i)
    (U : X.affineOpens) (e : Γ(pLine K,L.j ⁻¹ᵁ U.val) ≃+* Polynomial K)
    (l : ComponentEquation E i U) {x y : X} (g : x ⤳ y)
    (hy : y ∈ U.val) (hi : y ∈ (E i).support) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  let a : U.val := ⟨x, g.mem_open U.val.isOpen hy⟩
  let b : U.val := ⟨y, hy⟩
  letI : Nonempty U.val := ⟨b⟩
  letI : IsNoetherianRing Γ(X,U.val) := IsLocallyNoetherian.component_noetherian U
  letI := X.presheaf.algebra_section_stalk a
  letI := U.property.isLocalization_stalk a
  have hle : (U.property.primeIdealOf a).asIdeal ≤ (U.property.primeIdealOf b).asIdeal := by
    intro t ht
    by_contra hn
    have hm := (U.property.mem_basicOpen_iff_notMem_primeIdealOf b t).mpr hn
    exact (U.property.mem_basicOpen_iff_notMem_primeIdealOf a t).mp
      (g.mem_open (X.basicOpen t).isOpen hm) ht
  have hx : l.x ∈ (U.property.primeIdealOf b).asIdeal :=
    (support_iff (E i) U b).mp hi ((l.ideal _).mpr (dvd_refl _))
  exact QHD.PrincipalFibre.factorial (L.readOn U.val e) (L.readOn_onto U e) (x := l.x)
    (fun t => (L.readOn_kernel hL U e t).trans (l.ideal t))
    (U.property.primeIdealOf a).asIdeal (U.property.primeIdealOf b).asIdeal hle hx
    (X.presheaf.stalk a.val)

namespace TangentCharts

variable [IsLocalRing A] [IsProper f]

theorem factorial (D : TangentCharts Y E M V) (r : ExceptionalFamily f E) (x : X) :
    UniqueFactorizationMonoid (X.presheaf.stalk x) := by
  obtain ⟨y, i, g, hi⟩ := specializes_to_component r x
  rcases covers_point V y with hu | hv
  · exact factorial_of_line (Y i) (D.divisors.ideal i) (firstOpen V)
      (D.opens.coordinates i).left (D.onU i) g hu hi
  · exact factorial_of_line (Y i) (D.divisors.ideal i) (secondOpen V)
      (D.opens.coordinates i).right (D.onV i) g hv hi

/-- The stalk condition used by the divisorial comparison. -/
theorem normal (D : TangentCharts Y E M V) (r : ExceptionalFamily f E) (x : X) :
    IsIntegrallyClosed (X.presheaf.stalk x) := by
  letI := D.factorial r x
  infer_instance

end TangentCharts
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.specializes_to_component
#print axioms QHD.StacksBridge.OpenCech.factorial_of_line
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.factorial
#print axioms QHD.StacksBridge.OpenCech.TangentCharts.normal
