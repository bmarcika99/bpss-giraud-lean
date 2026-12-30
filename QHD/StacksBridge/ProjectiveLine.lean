import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.Cohomology.SerreComputation
import Mathlib.Tactic

/-! First adapter to the actual sheaf cohomology in Stacks. The monomial
count is proved here for P^1, including the negative-degree case. The
geometric computation is imported from the pinned Stacks repository,
not asserted as a new hypothesis. -/

namespace QHD.StacksBridge

open CategoryTheory CategoryTheory.Limits
open Stacks.ProjectiveSpace.Cohomology

noncomputable section

universe u

abbrev Mono (d : ℤ) := ↥(laurentMonomials 1 d (∅ : Set (Fin 2)))

/-- The nonnegative exponent pairs of total degree d are indexed by [0,d]. -/
def p1MonomialEquiv (d : ℤ) : Mono d ≃ ↥(Finset.Icc (0 : ℤ) d) where
  toFun e := ⟨e.val 0, by
    have he := mem_laurentMonomials.mp e.property
    have hs : e.val 0 + e.val 1 = d := by
      exact (Fin.sum_univ_two (fun i : Fin 2 => e.val i)).symm.trans he.1
    have h0 := he.2 0 (by simp)
    have h1 := he.2 1 (by simp)
    exact Finset.mem_Icc.mpr ⟨h0, by omega⟩⟩
  invFun a := ⟨fun i => if i = 0 then a.val else d - a.val, by
    apply mem_laurentMonomials.mpr
    constructor
    · simp [Fin.sum_univ_two]
    · intro i _
      have ha := Finset.mem_Icc.mp a.property
      fin_cases i <;> simp <;> omega⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    have he := mem_laurentMonomials.mp e.property
    have hs : e.val 0 + e.val 1 = d := by
      exact (Fin.sum_univ_two (fun i : Fin 2 => e.val i)).symm.trans he.1
    fin_cases i
    · change (if (0 : Fin 2) = 0 then e.val 0 else d - e.val 0) = e.val 0
      simp
    · change (if (1 : Fin 2) = 0 then e.val 0 else d - e.val 0) = e.val 1
      simp <;> omega
  right_inv a := by
    apply Subtype.ext
    change (if (0 : Fin 2) = 0 then a.val else d - a.val) = a.val
    simp

abbrev P1Coh (K : Type u) [Field K] (d : ℤ) (q : ℕ) :=
  twistCohomology K 1 d q

/-- The degree-zero cohomology, with the coefficient-field action. -/
def p1H0Iso (K : Type u) [Field K] (d : ℤ) :
    P1Coh K d 0 ≅ ModuleCat.of K (twistChart K 1 d (∅ : Set (Fin 2))) :=
  (serreTwistCohomology K 0 d).degreeZero

/-- The degree-one cohomology, expressed as the dual of degree -d-2. -/
def p1H1Iso (K : Type u) [Field K] (d : ℤ) :
    P1Coh K d 1 ≅ ModuleCat.of K
      (twistChart K 1 (-d - 2) (∅ : Set (Fin 2)) →ₗ[K] K) := by
  simpa using (serreTwistCohomology K 0 d).degreeTop

/-- A finite monomial basis of the actual H^0(P^1,O(d)). -/
def p1H0Basis (K : Type u) [Field K] (d : ℤ) :
    Module.Basis (Mono d) K (P1Coh K d 0) :=
  (twistChartBasis K 1 d (∅ : Set (Fin 2))).map
    (p1H0Iso K d).toLinearEquiv.symm

/-- A finite dual-monomial basis of the actual H^1(P^1,O(d)). -/
def p1H1Basis (K : Type u) [Field K] (d : ℤ) :
    Module.Basis (Mono (-d - 2)) K (P1Coh K d 1) :=
  (twistChartBasis K 1 (-d - 2) (∅ : Set (Fin 2))).dualBasis.map
    (p1H1Iso K d).toLinearEquiv.symm

/-- The dimensions required by the finite-cycle restriction interface. -/
theorem p1_h0_finrank (K : Type u) [Field K] (d : ℤ) :
    Module.finrank K (P1Coh K d 0) = (d + 1).toNat := by
  letI : Fintype (Mono d) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (p1H0Basis K d)]
  rw [Fintype.card_congr (p1MonomialEquiv d), Fintype.card_coe, Int.card_Icc]
  simp

theorem p1_h1_finrank (K : Type u) [Field K] (d : ℤ) :
    Module.finrank K (P1Coh K d 1) = (-d - 1).toNat := by
  letI : Fintype (Mono (-d - 2)) := Fintype.ofFinite _
  rw [Module.finrank_eq_card_basis (p1H1Basis K d)]
  rw [Fintype.card_congr (p1MonomialEquiv (-d - 2)), Fintype.card_coe, Int.card_Icc]
  have he : -d - 2 + 1 - 0 = -d - 1 := by omega
  rw [he]

/-- Higher cohomology of a twist on the projective line vanishes. -/
theorem p1_higher_isZero (K : Type u) [Field K] (d : ℤ) (q : ℕ) :
    IsZero (P1Coh K d (q + 2)) := by
  simpa [Nat.add_assoc] using
    (serreTwistCohomology K 0 d).vanishing (q + 1) (by omega)

/-- Integer-valued dimension formula in the normalization of Stage 5. -/
theorem p1_dimensions (K : Type u) [Field K] (d : ℤ) :
    (Module.finrank K (P1Coh K d 0) : ℤ) = max 0 (d + 1) ∧
    (Module.finrank K (P1Coh K d 1) : ℤ) = max 0 (-d - 1) := by
  rw [p1_h0_finrank, p1_h1_finrank]
  omega

end
end QHD.StacksBridge

#print axioms QHD.StacksBridge.p1_h0_finrank
#print axioms QHD.StacksBridge.p1_h1_finrank
#print axioms QHD.StacksBridge.p1_higher_isZero
#print axioms QHD.StacksBridge.p1_dimensions
#print axioms Stacks.ProjectiveSpace.Cohomology.serreTwistCohomology
