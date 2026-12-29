import QHD.Numerical.CycleEuler
import QHD.Geometry.CohomologyExact
import QHD.Numerical.LowPeeling

/-! Cohomology on finite exceptional cycles, conditional on the elementary
restriction exact sequences and the cohomology of O(d) on P^1. The dimension
conditions in CycleCohomologyData follow from finite_restriction_dimensions
in CohomologyExact, but this file does not yet construct the sheaves or
identify their cohomology with the dimension functions. In particular it
never assumes Giraud's formula or the two vanishing theorems. -/

namespace QHD.Geometry
open QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The three consequences of the restriction LES, for a line bundle of
multidegree deg and an effective cycle D enlarged by one component.
The bounds use the standard dimensions of O(n) on P^1, with n = deg_i - D E_i. -/
structure CycleCohomologyData (M : Intersection ι) (deg : ICycle ι) where
  h0 : ICycle ι → ℕ
  h1 : ICycle ι → ℕ
  h0_zero : h0 0 = 0
  h1_zero : h1 0 = 0
  stepEuler : ∀ D i, 0 ≤ D →
    (h0 (bump D i) : ℤ) - h1 (bump D i) =
      (h0 D : ℤ) - h1 D + (deg i - M.irow D i + 1)
  stepH0 : ∀ D i, 0 ≤ D →
    (h0 (bump D i) : ℤ) ≤ h0 D + max 0 (deg i - M.irow D i + 1)
  stepH1 : ∀ D i, 0 ≤ D →
    (h1 (bump D i) : ℤ) ≤ h1 D + max 0 (M.irow D i - deg i - 1)

/-- Verify a single step of the preceding interface from actual exact
linear maps, and the P^1 line-bundle dimensions. This is reusable when
cohomology is instantiated from a geometric library. -/
theorem curve_step_from_exact {K : Type*} [Field K]
    {A₀ B₀ C₀ A₁ B₁ C₁ : Type*}
    [AddCommGroup A₀] [Module K A₀] [FiniteDimensional K A₀]
    [AddCommGroup B₀] [Module K B₀] [FiniteDimensional K B₀]
    [AddCommGroup C₀] [Module K C₀] [FiniteDimensional K C₀]
    [AddCommGroup A₁] [Module K A₁] [FiniteDimensional K A₁]
    [AddCommGroup B₁] [Module K B₁] [FiniteDimensional K B₁]
    [AddCommGroup C₁] [Module K C₁] [FiniteDimensional K C₁]
    (a : A₀ →ₗ[K] B₀) (b : B₀ →ₗ[K] C₀) (δ : C₀ →ₗ[K] A₁)
    (c : A₁ →ₗ[K] B₁) (d : B₁ →ₗ[K] C₁)
    (ha : Function.Injective a) (hab : ExactAt a b) (hbδ : ExactAt b δ)
    (hδc : ExactAt δ c) (hcd : ExactAt c d) (hd : Function.Surjective d)
    (n : ℤ) (h0P1 : (Module.finrank K A₀ : ℤ) = max 0 (n+1))
    (h1P1 : (Module.finrank K A₁ : ℤ) = max 0 (-n-1)) :
    ((Module.finrank K B₀ : ℤ) - Module.finrank K B₁ =
       (Module.finrank K C₀ : ℤ) - Module.finrank K C₁ + n+1) ∧
    (Module.finrank K B₀ : ℤ) ≤ Module.finrank K C₀ + max 0 (n+1) ∧
    (Module.finrank K B₁ : ℤ) ≤ Module.finrank K C₁ + max 0 (-n-1) := by
  obtain ⟨he, h0, h1⟩ := finite_restriction_dimensions a b δ c d ha hab hbδ hδc hcd hd
  have hchi : max 0 (n+1) - max 0 (-n-1) = n+1 := by
    by_cases hn : 0 ≤ n+1
    · rw [max_eq_right hn, max_eq_left (show -n-1 ≤ 0 by omega)]
      omega
    · rw [max_eq_left (by omega : n+1 ≤ 0), max_eq_right (by omega : 0 ≤ -n-1)]
      omega
  refine ⟨?_, ?_, ?_⟩ <;> omega

namespace CycleCohomologyData

variable {M : Intersection ι} {deg : ICycle ι} (C : CycleCohomologyData M deg)

def chi (D : ICycle ι) : ℤ := (C.h0 D : ℤ) - C.h1 D

/-- Riemann--Roch on every effective cycle, deduced by induction on its
multiplicities. No rationality assumption is needed. -/
theorem euler_formula (D : ICycle ι) (hD : 0 ≤ D) :
    2 * C.chi D = M.eulerTwice deg D := by
  refine effective_cycle_induction (fun _ _ => True)
    (fun T => 2 * C.chi T = M.eulerTwice deg T) ?_ ?_ ?_ D hD
  · intro T hT hn
    have hp : ∃ i, 0 < T i := by
      by_contra he
      apply hn
      funext i
      change T i = (0 : ℤ)
      exact le_antisymm (le_of_not_gt (fun h => he ⟨i,h⟩)) (hT i)
    obtain ⟨i,hi⟩ := hp
    exact ⟨i,hi,trivial⟩
  · simp [chi, C.h0_zero, C.h1_zero]
  · intro T i hT hi _ hind
    have he := C.stepEuler (T-basisCycle i) i (sub_basis_nonneg hT hi)
    rw [bump_sub_basis] at he
    have hn := M.eulerTwice_bump deg (T-basisCycle i) i
    rw [bump_sub_basis] at hn
    unfold chi at hind ⊢
    omega

/-- The first cohomology of any effective cycle vanishes for a relatively
nef line bundle on a numerically rational resolution. This proves the
finite-cycle vanishing, not merely a generic predicate induction. -/
theorem nef_h1_zero (hr : M.RationalNumerical) (hdeg : ∀ i, 0 ≤ deg i)
    (D : ICycle ι) (hD : 0 ≤ D) : C.h1 D = 0 := by
  apply M.nef_cycle_induction hr (fun T => C.h1 T = 0) C.h1_zero _ D hD
  intro T i hT hi hrow hind
  have hdi : 0 ≤ deg i := hdeg i
  have he := C.stepH1 (T-basisCycle i) i (sub_basis_nonneg hT hi)
  rw [bump_sub_basis, hind, max_eq_left (show M.irow (T-basisCycle i) i - deg i - 1 ≤ 0 by
    omega)] at he
  omega

/-- Finite-cycle replacement for Fujino's vanishing theorem. The multidegree
is that of O(-Z0), where Z0 is the coefficientwise floor of Z_K. -/
theorem floor_anticanonical_h1_zero {z F : RCycle ι} {Z0 : ICycle ι}
    (hz : M.IsAnticanonical z) (hdecomp : z = castCycle Z0 + F)
    (hF : ∀ i, 0 ≤ F i ∧ F i < 1)
    (hdeg : ∀ i, deg i = -M.irow Z0 i) (D : ICycle ι) (hD : 0 ≤ D) : C.h1 D = 0 := by
  apply M.floor_anticanonical_induction hz hdecomp hF (fun T => C.h1 T = 0)
    C.h1_zero _ D hD
  intro T i hT hi hrow hind
  have he := C.stepH1 (T-basisCycle i) i (sub_basis_nonneg hT hi)
  have hadd : M.irow (Z0+T-basisCycle i) i =
      M.irow Z0 i + M.irow (T-basisCycle i) i := by
    have hsum : Z0+T-basisCycle i = Z0+(T-basisCycle i) := by abel
    rw [hsum]
    simp [Intersection.irow, mul_add, Finset.sum_add_distrib]
  rw [hadd] at hrow
  rw [bump_sub_basis, hind, hdeg i] at he
  rw [max_eq_left (show M.irow (T-basisCycle i) i - -M.irow Z0 i - 1 ≤ 0 by omega)] at he
  omega

/-- Permitted steps have strictly negative quotient degree. -/
theorem permitted_negative_degree (b : RCycle ι) (D : ICycle ι) (i : ι)
    (hdeg : ∀ j, M.row b j = (deg j : ℚ)) (hp : M.Permitted b D i) :
    deg i - M.irow D i < 0 := by
  change 0 < M.row (castCycle D - b) i at hp
  rw [M.row_sub, M.row_cast, hdeg i] at hp
  have h : (0 : ℤ) < M.irow D i - deg i := by exact_mod_cast hp
  omega

/-- The zero H^0 propagates along the permitted computation sequence. -/
theorem h0_zero_along_path (b : RCycle ι) (hdeg : ∀ j, M.row b j = (deg j : ℚ))
    {D W : ICycle ι} (p : UnitPath (M.Permitted b) D W)
    (hD : 0 ≤ D) (h0 : C.h0 D = 0) : C.h0 W = 0 := by
  have hstep : ∀ X i, 0 ≤ X → C.h0 X = 0 → M.Permitted b X i →
      C.h0 (bump X i) = 0 := by
    intro X i hX hzero hi
    have he := C.stepH0 X i hX
    have hd := permitted_negative_degree (M := M) (deg := deg) b X i hdeg hi
    rw [hzero, max_eq_left (show deg i - M.irow X i + 1 ≤ 0 by omega)] at he
    omega
  induction p with
  | nil x => exact h0
  | cons i hi tail ih =>
    exact ih (hD.trans (le_bump _ i)) (hstep _ i hD h0 hi)

/-- Giraud's formula on its effective exceptional divisor. Global H^1 is
identified with this finite-cycle H^1 by the vanishing for the relatively
nef twist and the global restriction LES (see below). -/
theorem giraud_cycle_formula (b : RCycle ι) (hdeg : ∀ j, M.row b j = (deg j : ℚ))
    {W : ICycle ι} (hw : M.LeastFeasible b W) (heff : 0 ≤ W) :
    C.h0 W = 0 ∧ 2*(C.h1 W : ℤ) = -M.eulerTwice deg W := by
  have hp := M.path_to_giraud hw heff
  have h0 := C.h0_zero_along_path b hdeg hp le_rfl C.h0_zero
  have he := C.euler_formula W heff
  unfold chi at he
  rw [h0] at he
  exact ⟨h0, by omega⟩

/-- The final logarithmic Giraud identity, in terms of actual restriction
cohomology dimensions. The remaining global restriction input is explicitly
named: H^1(V,L) = H^1(W,L|W). It follows from nef vanishing and H^2=0;
this module does not claim the geometric comparison already exists. -/
theorem log_giraud_formula {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hdeg : ∀ i, deg i = 2-M.valency i)
    {W : ICycle ι} (hw : M.LeastFeasible (Intersection.logClass z) W) (heff : 0 ≤ W)
    (globalH1 : ℤ) (globalRestriction : globalH1 = (C.h1 W : ℤ)) :
    2*globalH1 = M.logQuadraticTwice W := by
  have hrow : ∀ i, M.row (Intersection.logClass z) i = (deg i : ℚ) := by
    intro i
    rw [M.logClass_row hz, hdeg i]
    push_cast <;> rfl
  have hf := (C.giraud_cycle_formula _ hrow hw heff).2
  have hd : deg = fun i => 2-M.valency i := funext hdeg
  have he : M.eulerTwice deg W = -M.logQuadraticTwice W := by
    rw [hd, M.eulerTwice_log_degree]
  omega

end CycleCohomologyData

/-- The numerical rationality inequality follows from H^1(O_D)=0 and
constants on every nonempty effective cycle. For a rational singularity,
these are consequences of the global restriction LES and H^2=0, plus the
nonzero constant section. No ADE or Artin graph classification is needed. -/
theorem rationalNumerical_of_cycle_cohomology {M : Intersection ι}
    (C : CycleCohomologyData M (0 : ICycle ι))
    (hvan : ∀ D, 0 ≤ D → C.h1 D = 0)
    (hconst : ∀ D, 0 ≤ D → D ≠ 0 → 1 ≤ C.h0 D) : M.RationalNumerical := by
  intro D hD hn
  have he := C.euler_formula D hD
  have hv := hvan D hD
  have hp := hconst D hD hn
  unfold CycleCohomologyData.chi Intersection.eulerTwice at he
  have hz : Intersection.degreeSum D (0 : ICycle ι) = 0 := by
    simp [Intersection.degreeSum]
  rw [hv,hz] at he
  omega

/-- After nef vanishing, the global restriction LES identifies H^1 of the
bundle and of its effective Giraud divisor. Stated for actual linear maps
rather than assuming an equality of dimensions. -/
theorem h1_restriction_iso_dim {K : Type*} [Field K] {A B C : Type*}
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    (i : A →ₗ[K] B) (p : B →ₗ[K] C) (hex : ExactAt i p)
    (hs : Function.Surjective p) (hvan : Module.finrank K A = 0) :
    Module.finrank K B = Module.finrank K C := by
  have he := exactAt_rank_add hex
  rw [range_dim_of_surjective p hs] at he
  have hi := LinearMap.finrank_range_add_finrank_ker i
  omega

end QHD.Geometry

#print axioms QHD.Geometry.CycleCohomologyData.euler_formula
#print axioms QHD.Geometry.CycleCohomologyData.floor_anticanonical_h1_zero
#print axioms QHD.Geometry.CycleCohomologyData.nef_h1_zero
#print axioms QHD.Geometry.CycleCohomologyData.log_giraud_formula
