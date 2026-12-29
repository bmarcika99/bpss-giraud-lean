import QHD.Numerical.Canonical

/-! A reusable induction on effective exceptional cycles. The predicate H
can later be instantiated with vanishing of H^1 on a thickened exceptional
cycle, and `extend` proved by the restriction exact sequence on P^1. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem effective_cycle_induction (good : ICycle ι → ι → Prop)
    (H : ICycle ι → Prop)
    (choose : ∀ D, 0 ≤ D → D ≠ 0 → ∃ i, 0 < D i ∧ good D i)
    (base : H 0)
    (extend : ∀ D i, 0 ≤ D → 0 < D i → good D i → H (D - basisCycle i) → H D)
    (D : ICycle ι) (hD : 0 ≤ D) : H D := by
  classical
  have aux : ∀ n : ℕ, ∀ T : ICycle ι, 0 ≤ T → mass T ≤ (n : ℤ) → H T := by
    intro n
    induction n with
    | zero =>
      intro T hT hb
      by_cases he : T = 0
      · simpa [he] using base
      · obtain ⟨i, hi, _⟩ := choose T hT he
        have hprev := sub_basis_nonneg hT hi
        have hm : 0 ≤ mass (T-basisCycle i) := by
          have h : mass (0 : ICycle ι) ≤ mass (T-basisCycle i) := mass_mono hprev
          simpa [mass] using h
        rw [mass_sub_basis] at hm
        omega
    | succ n ih =>
      intro T hT hb
      by_cases he : T = 0
      · simpa [he] using base
      · obtain ⟨i, hi, hg⟩ := choose T hT he
        apply extend T i hT hi hg
        apply ih (T-basisCycle i) (sub_basis_nonneg hT hi)
        rw [mass_sub_basis]
        omega
  exact aux (mass D).toNat D hD (by omega)

namespace Intersection

/-- The finite-cycle replacement for Fujino's vanishing, abstracted over
its sole geometric input: the exact-sequence induction from a quotient
of degree at least -1. This is a theorem about predicates on cycles,
not yet a theorem about coherent sheaf cohomology. -/
theorem floor_anticanonical_induction (M : Intersection ι)
    {z F : RCycle ι} {Z0 : ICycle ι} (hz : M.IsAnticanonical z)
    (hdecomp : z = castCycle Z0 + F) (hF : ∀ i, 0 ≤ F i ∧ F i < 1)
    (H : ICycle ι → Prop) (base : H 0)
    (extend : ∀ D i, 0 ≤ D → 0 < D i → M.irow (Z0+D-basisCycle i) i ≤ 1 →
      H (D-basisCycle i) → H D)
    (D : ICycle ι) (hD : 0 ≤ D) : H D := by
  exact effective_cycle_induction (fun T i => M.irow (Z0+T-basisCycle i) i ≤ 1) H
    (fun T hT hne => M.floor_anticanonical_peel hz hdecomp hF hT hne)
    base extend D hD

/-- The analogous induction for relatively nef line bundles. -/
theorem nef_cycle_induction (M : Intersection ι) (hr : M.RationalNumerical)
    (H : ICycle ι → Prop) (base : H 0)
    (extend : ∀ D i, 0 ≤ D → 0 < D i → M.irow (D-basisCycle i) i ≤ 1 →
      H (D-basisCycle i) → H D)
    (D : ICycle ι) (hD : 0 ≤ D) : H D := by
  exact effective_cycle_induction (fun T i => M.irow (T-basisCycle i) i ≤ 1) H
    (fun T hT hne => M.rational_peel hr T hT hne) base extend D hD

end Intersection

#print axioms effective_cycle_induction
#print axioms Intersection.floor_anticanonical_induction
#print axioms Intersection.nef_cycle_induction

end QHD.Numerical
