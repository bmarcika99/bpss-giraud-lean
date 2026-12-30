import QHD.Numerical.OrderedResidues
import Mathlib.Algebra.Order.Star.Int

/-! Numerical canonical cycles, rationality, and the peeling lemma replacing
Fujino's analytic vanishing. No geometric rationality criterion is assumed
without naming it: RationalNumerical is precisely the cycle inequality
which must later be deduced for the intersection matrix of a rational
surface resolution. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

@[simp] theorem castCycle_add (x y : ICycle ι) :
    castCycle (x+y) = castCycle x + castCycle y := by
  funext i
  simp [castCycle]

@[simp] theorem castCycle_sub (x y : ICycle ι) :
    castCycle (x-y) = castCycle x - castCycle y := by
  funext i
  simp [castCycle]

/-- The basis cycle corresponding to a single exceptional curve. -/
def basisCycle (i : ι) : ICycle ι := fun j => if j = i then 1 else 0

@[simp] theorem basisCycle_same (i : ι) : basisCycle i i = 1 := by simp [basisCycle]

@[simp] theorem basisCycle_other {i j : ι} (h : j ≠ i) : basisCycle i j = 0 := by
  simp [basisCycle, h]

theorem sub_basis_nonneg {D : ICycle ι} (hD : 0 ≤ D) {i : ι} (hi : 0 < D i) :
    0 ≤ D - basisCycle i := by
  intro j
  change 0 ≤ D j - basisCycle i j
  by_cases he : j = i
  · subst j
    simp only [basisCycle_same]
    omega
  · rw [basisCycle_other he, sub_zero]
    exact hD j

@[simp] theorem mass_basis (i : ι) : mass (basisCycle i) = 1 := by
  classical
  simp [mass, basisCycle]

@[simp] theorem mass_sub_basis (D : ICycle ι) (i : ι) :
    mass (D - basisCycle i) = mass D - 1 := by
  simp [mass, Finset.sum_sub_distrib, basisCycle]

namespace Intersection

@[simp] theorem row_basis (M : Intersection ι) (i j : ι) :
    M.row (castCycle (basisCycle j)) i = (M.entry i j : ℚ) := by
  classical
  simp [row, castCycle, basisCycle, mul_ite]

/-- Adjunction for a rational exceptional curve: Z_K E_i = 2 - d_i. -/
def IsAnticanonical (M : Intersection ι) (z : RCycle ι) : Prop :=
  ∀ i, M.row z i = 2 + (M.entry i i : ℚ)

def canonicalExpression (M : Intersection ι) (D : ICycle ι) : ℤ :=
  ∑ i, D i * (M.irow D i - (2 + M.entry i i))

/-- Numerical rationality, i.e. D(D+K) ≤ -2 on nonzero effective cycles. -/
def RationalNumerical (M : Intersection ι) : Prop :=
  ∀ D : ICycle ι, 0 ≤ D → D ≠ 0 → M.canonicalExpression D ≤ -2

theorem anticanonical_exists (M : Intersection ι) : ∃ z, M.IsAnticanonical z := by
  obtain ⟨z, hz⟩ := M.row_surjective (fun i => 2 + (M.entry i i : ℚ))
  exact ⟨z, fun i => congrFun hz i⟩

theorem anticanonical_unique (M : Intersection ι) {x y : RCycle ι}
    (hx : M.IsAnticanonical x) (hy : M.IsAnticanonical y) : x = y := by
  apply M.rowLinear_injective
  funext i
  exact (hx i).trans (hy i).symm

theorem anticanonical_pos (M : Intersection ι) {z : RCycle ι}
    (hz : M.IsAnticanonical z) (hc : M.CutConnected)
    (hdiag : ∀ i, M.entry i i ≤ -2) (hstrict : ∃ i, M.entry i i < -2) :
    ∀ i, 0 < z i := by
  have hn : ∀ i, M.row z i ≤ 0 := by
    intro i
    rw [hz i]
    have h : (M.entry i i : ℚ) ≤ -2 := by exact_mod_cast hdiag i
    linarith
  have hne : z ≠ 0 := by
    obtain ⟨i, hi⟩ := hstrict
    intro h
    have hh := hz i
    rw [h, M.row_zero] at hh
    have hlt : (M.entry i i : ℚ) < -2 := by exact_mod_cast hi
    linarith
  exact M.cone_strict hc z hn hne

/-- A nonzero effective integral anticanonical cycle contradicts the
numerical rationality inequality. This avoids invoking the ADE classification. -/
theorem anticanonical_nonintegral (M : Intersection ι) {z : RCycle ι}
    (hz : M.IsAnticanonical z) (hr : M.RationalNumerical)
    (hpos : ∀ i, 0 ≤ z i) (hne : z ≠ 0) :
    ¬ ∃ D : ICycle ι, castCycle D = z := by
  rintro ⟨D, hD⟩
  have heff : 0 ≤ D := by
    intro i
    have hh := hpos i
    rw [← hD] at hh
    change 0 ≤ (D i : ℚ) at hh
    exact_mod_cast hh
  have hDne : D ≠ 0 := by
    intro h
    apply hne
    rw [← hD, h]
    funext i
    simp [castCycle]
  have hi : ∀ i, M.irow D i = 2 + M.entry i i := by
    intro i
    have hh := hz i
    rw [← hD, M.row_cast] at hh
    exact_mod_cast hh
  have hzero : M.canonicalExpression D = 0 := by
    simp [canonicalExpression, hi]
  have hh := hr D heff hDne
  omega

/-- The Giraud cycle shifts by an integral cycle under a numerical twist. -/
theorem feasible_translate (M : Intersection ι) (b : RCycle ι) (w d : ICycle ι) :
    M.Feasible (b - castCycle d) (w - d) ↔ M.Feasible b w := by
  have he : castCycle (w-d) - (b-castCycle d) = castCycle w - b := by
    funext i
    change ((w i - d i : ℤ) : ℚ) - (b i - (d i : ℚ)) = (w i : ℚ) - b i
    push_cast
    ring
  simp only [Feasible, he]

theorem least_translate (M : Intersection ι) {b : RCycle ι} {w : ICycle ι}
    (hw : M.LeastFeasible b w) (d : ICycle ι) :
    M.LeastFeasible (b - castCycle d) (w - d) := by
  refine ⟨(M.feasible_translate b w d).mpr hw.1, ?_⟩
  intro u hu
  have he : (u + d) - d = u := by abel
  have h := (M.feasible_translate b (u+d) d).mp (by rwa [he])
  have hb := hw.2 (u+d) h
  intro i
  have hh := hb i
  change w i ≤ u i + d i at hh
  change w i - d i ≤ u i
  omega

/-- Peeling lemma for the replacement of Fujino's vanishing theorem.
Write z = Z0 + F, with 0 ≤ F_i < 1. Every nonzero effective D admits a
component to remove such that (Z0+D-E_i) E_i ≤ 1. This is the exact
numerical condition for the quotient line bundle on P^1 to have H^1=0. -/
theorem floor_anticanonical_peel (M : Intersection ι) {z F : RCycle ι}
    {Z0 D : ICycle ι} (hz : M.IsAnticanonical z)
    (hdecomp : z = castCycle Z0 + F)
    (hF : ∀ i, 0 ≤ F i ∧ F i < 1)
    (hD : 0 ≤ D) (hne : D ≠ 0) :
    ∃ i, 0 < D i ∧ M.irow (Z0 + D - basisCycle i) i ≤ 1 := by
  classical
  have hp : ∃ i, 0 < (castCycle D - F) i := by
    have hex : ∃ i, 0 < D i := by
      by_contra hn
      apply hne
      funext i
      exact le_antisymm (le_of_not_gt (fun h => hn ⟨i,h⟩)) (hD i)
    obtain ⟨i, hi⟩ := hex
    have hh : (1 : ℤ) ≤ D i := by omega
    have hh' : (1 : ℚ) ≤ (D i : ℚ) := by exact_mod_cast hh
    refine ⟨i, ?_⟩
    change 0 < (D i : ℚ) - F i
    linarith [(hF i).2]
  obtain ⟨i, hi, hrow⟩ := M.exists_positive_negative_row (castCycle D - F) hp
  have hiD : 0 < D i := by
    change 0 < (D i : ℚ) - F i at hi
    exact_mod_cast (show (0 : ℚ) < (D i : ℚ) by linarith [(hF i).1])
  refine ⟨i, hiD, ?_⟩
  have hzrow := hz i
  rw [hdecomp, M.row_add] at hzrow
  rw [M.row_sub] at hrow
  have he : M.row (castCycle (Z0 + D - basisCycle i)) i < 2 := by
    rw [castCycle_sub, castCycle_add, M.row_sub, M.row_add, M.row_basis]
    linarith
  rw [M.row_cast] at he
  have hI : M.irow (Z0 + D - basisCycle i) i < 2 := by exact_mod_cast he
  omega

/-- Elementary peeling for relatively nef line bundles. The rationality
inequality guarantees a removable component with (D-E_i)E_i ≤ 1. -/
theorem rational_peel (M : Intersection ι) (hr : M.RationalNumerical)
    (D : ICycle ι) (hD : 0 ≤ D) (hne : D ≠ 0) :
    ∃ i, 0 < D i ∧ M.irow (D - basisCycle i) i ≤ 1 := by
  classical
  by_contra hn
  have hall : ∀ i, 0 ≤ D i * (M.irow D i - (2 + M.entry i i)) := by
    intro i
    by_cases h : 0 < D i
    · have hlt : 1 < M.irow (D-basisCycle i) i := by
        by_contra hc
        exact hn ⟨i, h, le_of_not_gt hc⟩
      have he : M.irow (D-basisCycle i) i = M.irow D i - M.entry i i := by
        have hh : M.row (castCycle (D-basisCycle i)) i =
            M.row (castCycle D) i - (M.entry i i : ℚ) := by
          rw [castCycle_sub, M.row_sub, M.row_basis]
        rw [M.row_cast, M.row_cast] at hh
        exact_mod_cast hh
      exact mul_nonneg (hD i) (by omega)
    · have hzero : D i = 0 := le_antisymm (le_of_not_gt h) (hD i)
      simp [hzero]
  have hnonneg : 0 ≤ M.canonicalExpression D := Finset.sum_nonneg (fun i _ => hall i)
  have hh := hr D hD hne
  omega

end Intersection

#print axioms Intersection.anticanonical_exists
#print axioms Intersection.anticanonical_nonintegral
#print axioms Intersection.least_translate
#print axioms Intersection.floor_anticanonical_peel
#print axioms Intersection.rational_peel

end QHD.Numerical
