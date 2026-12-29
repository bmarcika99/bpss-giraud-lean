import QHD.Log.NormalScaling
import QHD.StacksBridge.UntwistedSymbols

/-! # The tangent quotient and the normal kernel in a regular pair

Contraction with the normal generator reads the first coefficient.
The dual determinant supplies a preimage of a line coefficient and
recovers a normal coefficient whenever the first one vanishes. -/

noncomputable section

namespace QHD.Log
open QHD.Numerical

variable {ι : Type*} [DecidableEq ι] {K H : Type*} [Field K] [Algebra ℚ K]
    [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι} {atlas : Atlas P a}
    {U : Places atlas} {W : ICycle ι} {g : ComponentPair H}
    {C : Chart P} {k : ℤ}

theorem ComponentPair.Adapted.lift_line (e : g.Adapted C) (h : g.Regular C)
    {z : H} (hz : C.scalar k z ∈ C.R) :
    C.vanishes (C.left k ((g.q*z) • g.t) - C.scalar k z) := by
  have hr := Chart.scaled_regular h.unitTop h.tangent (h.low_mem hz)
  have he := Chart.vanishes_flip (e.wedge_left h hr)
  apply Chart.vanishes_chain he
  apply Chart.vanishes_of_eq (e.unit.mul hz)
  change C.toFrame.scale k *
    ((g.q*z*g.t.1)*g.n.2 - (g.q*z*g.t.2)*g.n.1) - C.toFrame.scale k * z = _
  unfold ComponentPair.det wedge Chart.scalar
  ring

namespace Places

variable (hg : ∀ p : U.Point, g.Regular (U.chart p))
include hg

theorem fits_tangent {x : H × H} (hx : U.fits (Rows.fields P) W x) :
    U.fits (Rows.line P) W (wedge x g.n) := by
  rw [U.fits_iff] at hx ⊢
  constructor
  · intro j hj
    have h := hg (.inl ⟨j,hj⟩)
    exact (Rows.line_test _ _ _).mpr
      (Chart.wedge_mem h.unitTop ((Rows.fields_test _ _ _).mp (hx.1 j hj)) h.normal)
  · intro C hC
    have h := hg (.inr ⟨C,hC⟩)
    exact (Rows.line_test _ _ _).mpr
      (Chart.wedge_mem h.unitTop ((Rows.fields_test _ _ _).mp (hx.2 C hC)) h.normal)

theorem fits_lift_line {z : H} (hz : U.fits (Rows.line P) W z) :
    U.fits (Rows.fields P) W ((g.q*z) • g.t) := by
  rw [U.fits_iff] at hz ⊢
  constructor
  · intro j hj
    have h := hg (.inl ⟨j,hj⟩)
    exact (Rows.fields_test _ _ _).mpr (Chart.scaled_regular h.unitTop h.tangent
      (h.low_mem ((Rows.line_test _ _ _).mp (hz.1 j hj))))
  · intro C hC
    have h := hg (.inr ⟨C,hC⟩)
    exact (Rows.fields_test _ _ _).mpr (Chart.scaled_regular h.unitTop h.tangent
      (h.low_mem ((Rows.line_test _ _ _).mp (hz.2 C hC))))

theorem fits_kernel_value {x : H × H} (hx : U.fits (Rows.fields P) W x) :
    U.fits (Rows.volume P) W (g.second x) := by
  rw [U.fits_iff] at hx ⊢
  constructor
  · intro j hj
    exact (Rows.volume_test _ _ _).mpr ((hg (.inl ⟨j,hj⟩)).second_mem
      ((Rows.fields_test _ _ _).mp (hx.1 j hj)))
  · intro C hC
    exact (Rows.volume_test _ _ _).mpr ((hg (.inr ⟨C,hC⟩)).second_mem
      ((Rows.fields_test _ _ _).mp (hx.2 C hC)))

end Places
end QHD.Log

#print axioms QHD.Log.ComponentPair.Adapted.lift_line
#print axioms QHD.Log.Places.fits_tangent
#print axioms QHD.Log.Places.fits_lift_line
#print axioms QHD.Log.Places.fits_kernel_value
