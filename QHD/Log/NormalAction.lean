import QHD.Log.ParameterAtlas
import QHD.Log.PrimitiveNormal

/-! # The vector underlying a logarithmic one-form

Contraction with the ordered volume form sends a vector (p,q) to
(-q,p). Calculating in that convention fixes both signs in the
normal and tangential residue tests.
-/

noncomputable section

namespace QHD.Log

variable {K H : Type*} [Field K] [Field H] [Algebra K H] {P : Plane K H}

namespace Plane

def action (P : Plane K H) (w : H × H) : Derivation K H H :=
  w.2 • P.D - w.1 • P.E

def atFunction (P : Plane K H) (z : H) : (H × H) →ₗ[H] H :=
  P.D z • LinearMap.snd H H H - P.E z • LinearMap.fst H H H

theorem atFunction_apply (z : H) (w : H × H) :
    P.atFunction z w = P.action w z := by
  change P.D z * w.2 - P.E z * w.1 = w.2 * P.D z - w.1 * P.E z
  ring

end Plane

namespace Chart

variable {C : Chart P}

theorem action_coordinates (hd : C.top 0 1 = 1) (w : H × H) (z : H) :
    P.action w z = C.right 0 w * C.X z - C.left 0 w * C.Y z := by
  change w.2 * P.D z - w.1 * P.E z = _
  rw [P.dual C.X z, P.dual C.Y z]
  unfold top at hd
  rw [mul_one] at hd
  unfold right left coeff
  linear_combination -(w.2 * P.D z - w.1 * P.E z) * hd

/-- Each element of the branch ring is a fraction with denominator
invertible there. No choice of a uniformizer is part of this condition. -/
def LocalValues (C : Chart P) {R : Type*} [CommRing R] (j : R →+* H) : Prop :=
  ∀ z ∈ C.R, ∃ s t : R, j t ≠ 0 ∧ (j t)⁻¹ ∈ C.R ∧ j s = z * j t

theorem LocalValues.derivative {R : Type*} [CommRing R] {j : R →+* H}
    (loc : C.LocalValues j) {δ : Derivation K H H}
    (h : ∀ s, C.vanishes (δ (j s))) {z : H} (hz : z ∈ C.R) :
    C.vanishes (δ z) := by
  obtain ⟨s,t,ht,hi,e⟩ := loc _ hz
  apply vanishes_of_eq (((h s).sub ((h t).mul hz)).mul hi)
  rw [e,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  <;> ring

/-- The order-one equation may differ from the parameter by any local
unit. Its logarithmic derivative is independent of this choice modulo x. -/
theorem normal_action (hd : C.top 0 1 = 1) (ad : C.Adapted)
    {w : H × H} (h : ∀ z ∈ C.R, C.vanishes (P.action w z))
    {y : H} (hy : y ∈ C.R) (hx : C.X y = 0) (ht : C.Y y = 1)
    {u v c : H} (hu : u ∈ C.R) (hv : v ∈ C.R) (huv : u * v = 1)
    (e : P.action w (C.x * u) = (C.x * u) * c)
    (hc : C.vanishes (c - 1)) :
    C.vanishes (C.left 0 w) ∧ C.vanishes (C.right 0 w - 1) := by
  constructor
  · have a := h y hy
    rw [action_coordinates hd w y,hx,ht,mul_zero,mul_one,zero_sub] at a
    apply vanishes_of_eq (a.mul (C.R.neg_mem C.R.one_mem))
    ring
  · have hδ : P.action w C.x = C.right 0 w * C.x := by
      rw [action_coordinates hd w C.x,ad.euler,ad.tangent,mul_zero,sub_zero]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hδ] at e
    have eq : P.action w u = u * (c - C.right 0 w) := by
      apply mul_left_cancel₀ C.hx
      linear_combination e
    apply vanishes_of_eq (hc.sub ((h u hu).mul hv))
    rw [eq,mul_right_comm u,huv]
    ring

end Chart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [CharZero K] [Algebra ℚ K]
    {M : QHD.Numerical.Intersection ι} {d : PowerData K H M}

theorem ParameterAtlas.second_parameter (B : ParameterAtlas d) (i : ι) :
    ∃ y ∈ (B.atlas.branch i).chart.R,
      (B.atlas.branch i).chart.X y = 0 ∧ (B.atlas.branch i).chart.Y y = 1 := by
  let b := B.exceptional i
  refine ⟨b.basis.η,b.second,?_,b.basis.values.2.2⟩
  change b.basis.ξ * b.basis.D b.basis.η = 0
  rw [b.basis.values.2.1,mul_zero]

end QHD.Log

#print axioms QHD.Log.Chart.normal_action
