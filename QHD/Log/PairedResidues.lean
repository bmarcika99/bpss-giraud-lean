import QHD.Log.FrameDeterminant

/-! # Reduction of the determinant coordinates

The second coordinate is compared with the intrinsic right coefficient
only when the first is zero. No tangent splitting across opens is used. -/

noncomputable section

namespace QHD.Log
variable {K H : Type*} [Field K] [Field H] [Algebra K H] {P : Plane K H}
    {C : Chart P}

namespace Chart
variable {x y z a b : H}

theorem vanishes_of_eq (h : C.vanishes x) (e : y = x) : C.vanishes y :=
  e.symm ▸ h

theorem vanishes_chain (h : C.vanishes (x-y)) (g : C.vanishes (y-z)) :
    C.vanishes (x-z) := by
  simpa only [sub_add_sub_cancel] using h.add g

theorem vanishes_flip (h : C.vanishes (x-y)) : C.vanishes (y-x) := by
  have hz : C.vanishes 0 := ⟨0,C.R.zero_mem,(mul_zero _).symm⟩
  simpa only [zero_sub,neg_sub] using hz.sub h

theorem vanishes_change (h : C.vanishes (x-y)) :
    C.vanishes (x-z) ↔ C.vanishes (y-z) :=
  ⟨vanishes_chain (vanishes_flip h),vanishes_chain h⟩

theorem vanishes_scale (ha : a ∈ C.R) (hb : b ∈ C.R) (e : C.vanishes (a*b-1))
    (hx : x ∈ C.R) (hy : y ∈ C.R) :
    C.vanishes (a*x-y) ↔ C.vanishes (x-b*y) := by
  constructor
  · intro h
    apply Chart.vanishes_of_eq ((h.mul hb).sub (e.mul hx))
    ring
  · intro h
    apply Chart.vanishes_of_eq ((h.mul ha).add (e.mul hy))
    ring

end Chart

namespace ComponentPair
variable {B : ComponentPair H} {k : ℤ}

theorem Regular.dual_det (h : B.Regular C) :
    (B.q * (C.toFrame.scale 0)⁻¹) * C.scalar 0 B.det = B.q * B.det := by
  rw [← h.dual_formula,Chart.top_formula h.unitTop,zpow_zero,inv_one,one_mul]

theorem Adapted.low_iff (e : B.Adapted C) (h : B.Regular C) {x z : H}
    (hx : C.scalar k x ∈ C.R) (hz : z ∈ C.R) :
    C.vanishes (C.top k (B.q*x)-z) ↔ C.vanishes (C.scalar k x-C.scalar 0 B.det*z) := by
  rw [h.dual_formula]
  exact Chart.vanishes_scale h.dual h.det_mem (by rw [h.dual_det]; exact e.unit) hx hz

theorem Adapted.wedge_left (e : B.Adapted C) (h : B.Regular C) {y : H × H}
    (hy : C.regular k y) :
    C.vanishes (C.scalar k (wedge y B.n) - C.left k y) := by
  rw [Chart.wedge_formula h.unitTop]
  apply Chart.vanishes_of_eq ((e.right.mul hy.1).sub (e.left.mul hy.2))
  ring

theorem Adapted.first_iff (e : B.Adapted C) (h : B.Regular C) {y : H × H} {z : H}
    (hy : C.regular k y) (hz : z ∈ C.R) :
    C.vanishes (C.top k (B.first y)-z) ↔ C.vanishes (C.left k y-C.scalar 0 B.det*z) :=
  (e.low_iff h (Chart.wedge_mem h.unitTop hy h.normal) hz).trans
    (Chart.vanishes_change (e.wedge_left h hy))

theorem Adapted.second_diff (e : B.Adapted C) (h : B.Regular C) {y : H × H}
    (hy : C.regular k y) (hl : C.vanishes (C.left k y)) :
    C.vanishes (C.top k (B.second y)-C.right k y) := by
  let a := B.q * (C.toFrame.scale 0)⁻¹
  have hu : C.vanishes (a * C.scalar 0 B.det - 1) := by
    unfold a
    rw [h.dual_det]
    exact e.unit
  have ht : C.vanishes (a * C.left 0 B.t - 1) := by
    have hc : C.vanishes (C.scalar 0 B.det - C.left 0 B.t) := e.wedge_left h h.tangent
    apply Chart.vanishes_of_eq (hu.sub (hc.mul h.dual))
    unfold a
    ring
  unfold second
  rw [h.dual_formula,wedge_swap,Chart.scalar,mul_neg]
  have hw := Chart.wedge_formula h.unitTop k y B.t
  unfold Chart.scalar at hw
  rw [hw]
  apply Chart.vanishes_of_eq ((ht.mul hy.2).sub ((hl.mul h.tangent.2).mul h.dual))
  unfold a
  ring

theorem Adapted.reconstruct (e : B.Adapted C) (h : B.Regular C) {z : H}
    (hz : C.top k z ∈ C.R) :
    C.vanishes (C.top k (B.q*B.det*z) - C.top k z) := by
  have he : C.top k (B.q*B.det*z) - C.top k z = (B.q*B.det-1) * C.top k z := by
    rw [Chart.top_formula h.unitTop,Chart.top_formula h.unitTop]
    ring
  rw [he]
  exact e.unit.mul hz

end ComponentPair
end QHD.Log

#print axioms QHD.Log.ComponentPair.Adapted.low_iff
#print axioms QHD.Log.ComponentPair.Adapted.first_iff
#print axioms QHD.Log.ComponentPair.Adapted.second_diff
#print axioms QHD.Log.ComponentPair.Adapted.reconstruct
