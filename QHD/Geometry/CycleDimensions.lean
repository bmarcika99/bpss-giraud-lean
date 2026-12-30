import QHD.Geometry.FiniteCycleNumerics
import QHD.Numerical.ConnectedPeeling

/-!
For a sheaf F, let B denote a twist and D the cycle on which we restrict it.
Only effective B and D have a geometric meaning. In particular we never
ask for the restriction sequence for a negative divisor. The field-valued
realization of these functions is in QHD.StacksBridge.ResolutionCycles.
-/

namespace QHD.Geometry
open QHD.Numerical
open QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem induction_by_bumps (P : ICycle ι → Prop) (base : P 0)
    (step : ∀ D i, 0 ≤ D → P D → P (bump D i)) (D : ICycle ι) (hD : 0 ≤ D) : P D := by
  refine effective_cycle_induction (fun _ _ => True) P ?_ base ?_ D hD
  · intro T hT hn
    by_contra he
    apply hn
    funext i
    exact le_antisymm (le_of_not_gt (fun hp => he ⟨i, hp, trivial⟩)) (hT i)
  · intro T i hT hi _ ih
    have h := step (T - basisCycle i) i (sub_basis_nonneg hT hi) ih
    rwa [bump_sub_basis] at h

theorem basis_nonneg (i : ι) : 0 ≤ basisCycle i := by
  intro j
  by_cases h : j = i <;> simp [basisCycle, h]

theorem inner_nonneg (M : Intersection ι) : 0 ≤ M.innerCycle := by
  intro i
  change (0 : ℤ) ≤ if 2 ≤ M.valency i then 1 else 0
  split <;> norm_num

structure CycleDimensions (ι : Type*) where
  h : ICycle ι → ℤ
  q0 : ICycle ι → ICycle ι → ℕ
  q1 : ICycle ι → ICycle ι → ℕ
  im : ICycle ι → ICycle ι → ℤ

namespace CycleDimensions

variable (P : CycleDimensions ι)

def chi (B D : ICycle ι) : ℤ := (P.q0 B D : ℤ) - P.q1 B D

/-- All four quantities come from the same restriction map. -/
structure Valid : Prop where
  zero : ∀ B, 0 ≤ B → P.q0 B 0 = 0 ∧ P.q1 B 0 = 0
  bounds : ∀ B D, 0 ≤ B → 0 ≤ D →
    0 ≤ P.im B D ∧ P.im B D ≤ P.q0 B D ∧ (P.q1 B D : ℤ) ≤ P.h B
  difference : ∀ B D, 0 ≤ B → 0 ≤ D →
    P.h (B + D) - P.h B = P.chi B D - P.im B D
  stable : ∀ B, 0 ≤ B → ∃ D, 0 ≤ D ∧ P.h B = (P.q1 B D : ℤ)

/-- The three estimates for the step on the component i, with both
twists already subtracted in n. -/
def Step (B D : ICycle ι) (i : ι) (n : ℤ) : Prop :=
  P.chi B (bump D i) = P.chi B D + n + 1 ∧
  (P.q0 B (bump D i) : ℤ) ≤ P.q0 B D + max 0 (n + 1) ∧
  (P.q1 B (bump D i) : ℤ) ≤ P.q1 B D + max 0 (-n - 1)

def Line (M : Intersection ι) (d : ICycle ι) : Prop :=
  ∀ B D i, 0 ≤ B → 0 ≤ D → P.Step B D i (d i - M.irow B i - M.irow D i)

def Constants : Prop :=
  ∀ D, 0 ≤ D → D ≠ 0 → 1 ≤ P.im 0 D

variable {P} {M : Intersection ι} {d : ICycle ι}

def lineData (v : P.Valid) (l : P.Line M d) (B : ICycle ι) (hB : 0 ≤ B) :
    CycleCohomologyData M (fun i => d i - M.irow B i) where
  h0 := P.q0 B
  h1 := P.q1 B
  h0_zero := (v.zero B hB).1
  h1_zero := (v.zero B hB).2
  stepEuler := by
    intro D i hD
    have h := (l B D i hB hD).1
    unfold chi at h
    omega
  stepH0 := by
    intro D i hD
    exact (l B D i hB hD).2.1
  stepH1 := by
    intro D i hD
    have h := (l B D i hB hD).2.2
    rw [show -(d i - M.irow B i - M.irow D i) =
      M.irow D i - (d i - M.irow B i) by omega] at h
    exact h

theorem irow_origin (M : Intersection ι) (i : ι) : M.irow 0 i = 0 := by
  simp [Intersection.irow]

def originData (v : P.Valid) (l : P.Line M d) : CycleCohomologyData M d where
  h0 := P.q0 0
  h1 := P.q1 0
  h0_zero := (v.zero 0 le_rfl).1
  h1_zero := (v.zero 0 le_rfl).2
  stepEuler := by
    intro D i hD
    have h := (l 0 D i le_rfl hD).1
    rw [irow_origin, sub_zero] at h
    unfold chi at h
    omega
  stepH0 := by
    intro D i hD
    simpa only [irow_origin, sub_zero] using (l 0 D i le_rfl hD).2.1
  stepH1 := by
    intro D i hD
    have h := (l 0 D i le_rfl hD).2.2
    rw [irow_origin, sub_zero, neg_sub] at h
    exact h

theorem rational (v : P.Valid) (l : P.Line M 0) (h : P.h 0 = 0)
    (unit : P.Constants) : M.RationalNumerical := by
  apply rationalNumerical_of_cycle_cohomology (originData v l)
  · intro D hD
    have b := (v.bounds 0 D le_rfl hD).2.2
    change P.q1 0 D = 0
    omega
  · intro D hD hn
    have b := (v.bounds 0 D le_rfl hD).2.1
    have c := unit D hD hn
    change 1 ≤ P.q0 0 D
    omega

theorem full_image (v : P.Valid) {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (ha : P.h (B + D) = 0) : P.im B D = P.q0 B D := by
  obtain ⟨_, h₀, h₁⟩ := v.bounds B D hB hD
  have e := v.difference B D hB hD
  unfold chi at e
  omega

theorem vanishing_of_nef (v : P.Valid) (l : P.Line M d) (hr : M.RationalNumerical)
    {B : ICycle ι} (hB : 0 ≤ B) (hne : ∀ i, M.irow B i ≤ d i) : P.h B = 0 := by
  obtain ⟨D,hD,he⟩ := v.stable B hB
  have hv : P.q1 B D = 0 := (lineData v l B hB).nef_h1_zero hr
    (fun i => sub_nonneg.mpr (hne i)) D hD
  rw [he, hv, Int.ofNat_zero]

/-- Giraud on the resolution. The formula on W is upgraded by nef
vanishing on the twist and the restriction exact sequence. -/
theorem giraud (v : P.Valid) (l : P.Line M d) (hr : M.RationalNumerical)
    {b : RCycle ι} (hb : ∀ i, M.row b i = (d i : ℚ))
    {W : ICycle ι} (hw : M.LeastFeasible b W) (heff : 0 ≤ W) :
    P.h W = 0 ∧ 2 * P.h 0 = -M.eulerTwice d W := by
  have hn : ∀ i, M.irow W i ≤ d i := by
    intro i
    have h := hw.1 i
    rw [M.row_sub, M.row_cast, hb i] at h
    exact_mod_cast sub_nonpos.mp h
  have hv := vanishing_of_nef v l hr heff hn
  have h₀ : P.q0 0 W = 0 :=
    ((originData v l).giraud_cycle_formula b hb hw heff).1
  have hc : 2 * P.chi 0 W = M.eulerTwice d W := (originData v l).euler_formula W heff
  have hi := full_image v le_rfl heff (by rw [zero_add]; exact hv)
  have he := v.difference 0 W le_rfl heff
  rw [zero_add, hi, h₀] at he
  exact ⟨hv, by omega⟩

theorem floor_vanishing (v : P.Valid) (l : P.Line M 0) {z : RCycle ι}
    (hz : M.IsAnticanonical z) (hp : ∀ i, 0 < z i) : P.h (floorCycle z) = 0 := by
  let B := floorCycle z
  have hB : 0 ≤ B := floorCycle_nonneg z (fun i => (hp i).le)
  let F := z - castCycle B
  have hF : ∀ i, 0 ≤ F i ∧ F i < 1 := by
    intro i
    change 0 ≤ z i - (⌊z i⌋ : ℚ) ∧ z i - (⌊z i⌋ : ℚ) < 1
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (z i)]⟩
  obtain ⟨D,hD,he⟩ := v.stable B hB
  have hv : P.q1 B D = 0 :=
    (lineData v l B hB).floor_anticanonical_h1_zero (Z0 := B) (F := F)
      hz (by unfold F; abel) hF (fun i => zero_sub _) D hD
  exact he.trans (by rw [hv, Int.ofNat_zero])

/-- The nonzero H⁰ of the first component is handled by constants.
At later steps the quotient has degree -1, so both cohomology groups vanish. -/
theorem max_floor_vanishing (v : P.Valid) (l : P.Line M 0) (h : P.h 0 = 0)
    (unit : P.Constants) {z : RCycle ι} (hz : M.IsAnticanonical z)
    (hp : ∀ i, 0 < z i) (hc : M.CutConnected)
    (hd : ∀ i, 2 ≤ M.valency i → M.entry i i ≤ -2)
    (hn : ∃ i, 3 ≤ M.valency i) : P.h (M.maxFloorInner z) = 0 := by
  apply M.connected_max_floor_induction hz hp hc hd hn (fun B => P.h B = 0)
    (floor_vanishing v l hz hp)
  · intro i
    have hi : basisCycle i ≠ (0 : ICycle ι) := by
      intro he
      have hh := congrFun he i
      simpa using hh
    have hu := unit _ (basis_nonneg i) hi
    have he := v.difference 0 (basisCycle i) le_rfl (basis_nonneg i)
    have hc₀ := (l 0 0 i le_rfl le_rfl).1
    have hb := (v.bounds 0 (basisCycle i) le_rfl (basis_nonneg i)).2.1
    have hb' := (v.bounds 0 (basisCycle i) le_rfl (basis_nonneg i)).2.2
    rw [zero_add] at he
    simp only [bump_eq_add_basis, zero_add, irow_origin, Pi.zero_apply, chi,
      (v.zero 0 le_rfl).1, (v.zero 0 le_rfl).2] at hc₀
    unfold chi at he
    omega
  · intro x i hl _ hi hr ih
    have hB := (floorCycle_nonneg z (fun j => (hp j).le)).trans
      (M.extra_sub_basis_ge_floor hl hi)
    let B := x - basisCycle i
    have e := v.difference B (basisCycle i) hB (basis_nonneg i)
    have b := v.bounds B (basisCycle i) hB (basis_nonneg i)
    have t := l B 0 i hB le_rfl
    have r : M.irow B i = 1 := hr
    simp only [Step, bump_eq_add_basis, zero_add, irow_origin, Pi.zero_apply, r,
      (v.zero B hB).1, (v.zero B hB).2] at t
    have hx : B + basisCycle i = x := sub_add_cancel _ _
    rw [hx] at e
    unfold chi at e
    change P.h B = 0 at ih
    omega

end CycleDimensions
end QHD.Geometry

#print axioms QHD.Geometry.CycleDimensions.rational
#print axioms QHD.Geometry.CycleDimensions.giraud
#print axioms QHD.Geometry.CycleDimensions.max_floor_vanishing
