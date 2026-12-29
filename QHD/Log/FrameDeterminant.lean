import QHD.Log.OrderChange

/-! # Determinants of two logarithmic fields

We use the atlas convention top(0,1) = 1. The determinant of the two
rational coefficient vectors then represents a section of L. Only the
first vector carries the additional cycle in the mixed determinant. -/

noncomputable section

namespace QHD.Log
variable {K H : Type*} [Field K] [Field H] [Algebra K H] {P : Plane K H}
    {C : Chart P}

def wedge (v w : H × H) : H := v.1 * w.2 - v.2 * w.1

theorem wedge_swap (v w : H × H) : wedge v w = -wedge w v := by
  unfold wedge
  ring

namespace Chart

theorem scale_zero_ne (C : Chart P) : C.toFrame.scale 0 ≠ 0 := by
  simpa only [Frame.scale,zpow_zero,inv_one,mul_one] using C.hg

theorem top_formula (hd : C.top 0 1 = 1) (k : ℤ) (z : H) :
    C.top k z = (C.x ^ k)⁻¹ * z := by
  unfold top Frame.scale at hd ⊢
  simp only [zpow_zero,inv_one,mul_one] at hd
  calc
    _ = (C.g * (C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ)) * ((C.x ^ k)⁻¹ * z) := by ring
    _ = _ := by rw [hd,one_mul]

theorem scalar_product (hd : C.top 0 1 = 1) (k : ℤ) (a z : H) :
    C.scalar k (a*z) = C.scalar 0 a * C.top k z := by
  rw [top_formula hd]
  simp only [scalar,Frame.scale,zpow_zero,inv_one,mul_one]
  ring

theorem wedge_formula (hd : C.top 0 1 = 1) (k : ℤ) (v w : H × H) :
    C.scalar k (wedge v w) =
      C.left k v * C.right 0 w - C.right k v * C.left 0 w := by
  unfold top at hd
  rw [mul_one] at hd
  calc
    _ = C.scalar k (wedge v w) *
        (C.toFrame.scale 0 * (C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ)) := by
          rw [hd,mul_one]
    _ = _ := by unfold scalar wedge left right coeff; ring

theorem wedge_mem (hd : C.top 0 1 = 1) {k : ℤ} {v w : H × H}
    (hv : C.regular k v) (hw : C.regular 0 w) : C.scalar k (wedge v w) ∈ C.R := by
  rw [wedge_formula hd]
  exact C.R.sub_mem (C.R.mul_mem hv.1 hw.2) (C.R.mul_mem hv.2 hw.1)

theorem combine (hd : C.top 0 1 = 1) {k : ℤ} {v w : H × H} {a b : H}
    (hv : C.regular 0 v) (hw : C.regular 0 w)
    (ha : C.top k a ∈ C.R) (hb : C.top k b ∈ C.R) :
    C.regular k (a • v + b • w) := by
  have he (Z : Derivation K H H) :
      C.scalar k (coeff P Z (a • v + b • w)) =
        C.scalar 0 (coeff P Z v) * C.top k a + C.scalar 0 (coeff P Z w) * C.top k b := by
    rw [← scalar_product hd,← scalar_product hd]
    change C.toFrame.scale k * (Z P.ξ * (a*v.1 + b*w.1) + Z P.η * (a*v.2 + b*w.2)) = _
    unfold scalar coeff
    ring
  change C.scalar k (coeff P C.X (a • v + b • w)) ∈ C.R ∧
    C.scalar k (coeff P C.Y (a • v + b • w)) ∈ C.R
  rw [he,he]
  exact ⟨C.R.add_mem (C.R.mul_mem hv.1 ha) (C.R.mul_mem hw.1 hb),
    C.R.add_mem (C.R.mul_mem hv.2 ha) (C.R.mul_mem hw.2 hb)⟩

end Chart

/-- A pair of fields together with a dual determinant coefficient. -/
structure ComponentPair (H : Type*) [Field H] where
  t : H × H
  n : H × H
  q : H

namespace ComponentPair

variable (B : ComponentPair H)

def det := wedge B.t B.n

structure Regular (C : Chart P) : Prop where
  unitTop : C.top 0 1 = 1
  tangent : C.regular 0 B.t
  normal : C.regular 0 B.n
  dual : B.q * (C.toFrame.scale 0)⁻¹ ∈ C.R

/-- These congruences are imposed only at the selected component. -/
structure Adapted (C : Chart P) : Prop where
  left : C.vanishes (C.left 0 B.n)
  right : C.vanishes (C.right 0 B.n - 1)
  unit : C.vanishes (B.q * B.det - 1)

def first (v : H × H) := B.q * wedge v B.n
def second (v : H × H) := B.q * wedge B.t v

theorem first_combine (a b : H) :
    B.first (a • B.t + b • B.n) = B.q * B.det * a := by
  change B.q * ((a*B.t.1+b*B.n.1)*B.n.2 - (a*B.t.2+b*B.n.2)*B.n.1) = _
  unfold det wedge
  ring

theorem second_combine (a b : H) :
    B.second (a • B.t + b • B.n) = B.q * B.det * b := by
  change B.q * (B.t.1*(a*B.t.2+b*B.n.2) - B.t.2*(a*B.t.1+b*B.n.1)) = _
  unfold det wedge
  ring

variable {B} {k : ℤ}

theorem Regular.det_mem (h : B.Regular C) : C.scalar 0 B.det ∈ C.R :=
  Chart.wedge_mem h.unitTop h.tangent h.normal

theorem Regular.dual_formula (h : B.Regular C) (k : ℤ) (z : H) :
    C.top k (B.q*z) = (B.q * (C.toFrame.scale 0)⁻¹) * C.scalar k z := by
  have he := Chart.scalar_product h.unitTop k 1 z
  rw [one_mul] at he
  rw [he,Chart.top_formula h.unitTop,Chart.top_formula h.unitTop]
  unfold Chart.scalar
  rw [mul_one]
  calc
    _ = (C.toFrame.scale 0)⁻¹ * C.toFrame.scale 0 * ((C.x ^ k)⁻¹ * (B.q*z)) := by
      rw [inv_mul_cancel₀ C.scale_zero_ne,one_mul]
    _ = _ := by ring

theorem Regular.low_mem (h : B.Regular C) {z : H} (hz : C.scalar k z ∈ C.R) :
    C.top k (B.q*z) ∈ C.R := by
  rw [h.dual_formula]
  exact C.R.mul_mem h.dual hz

theorem Regular.first_mem (h : B.Regular C) {y : H × H} (hy : C.regular k y) :
    C.top k (B.first y) ∈ C.R :=
  h.low_mem (Chart.wedge_mem h.unitTop hy h.normal)

theorem Regular.second_mem (h : B.Regular C) {y : H × H} (hy : C.regular k y) :
    C.top k (B.second y) ∈ C.R := by
  unfold second
  apply h.low_mem
  rw [wedge_swap,Chart.scalar,mul_neg]
  exact C.R.neg_mem (Chart.wedge_mem h.unitTop hy h.tangent)

end ComponentPair
end QHD.Log

#print axioms QHD.Log.Chart.wedge_formula
#print axioms QHD.Log.Chart.combine
#print axioms QHD.Log.ComponentPair.Regular.dual_formula
