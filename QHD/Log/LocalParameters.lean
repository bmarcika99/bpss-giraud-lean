import QHD.Log.CotangentCoordinates
import QHD.Log.DivisorialSections

/-! # Logarithmic charts in regular parameters

The frame is the inverse Jacobian. At a component the first parameter
is its equation and the Jacobian has one additional factor of it.
Only regularity of the two derivations and the residual unit need to
be checked on the local subalgebra. -/

noncomputable section

namespace QHD.Log

variable {K H : Type*} [Field K] [Field H] [Algebra K H]

namespace Coordinates

variable (b : Coordinates K H)

theorem values :
    (b.D b.ξ = 1 ∧ b.E b.ξ = 0) ∧ (b.D b.η = 0 ∧ b.E b.η = 1) :=
  ⟨Prod.mk.inj ((b.coords b.ξ).symm.trans b.dξ),
    Prod.mk.inj ((b.coords b.η).symm.trans b.dη)⟩

theorem first_ne : b.ξ ≠ 0 := by
  intro h
  have he := b.values.1.1
  rw [h,map_zero] at he
  exact zero_ne_one he

def jac (P : Plane K H) : H := b.D P.ξ * b.E P.η - b.D P.η * b.E P.ξ

theorem jac_inverse (P : Plane K H) :
    b.jac P * (P.D b.ξ * P.E b.η - P.D b.η * P.E b.ξ) = 1 := by
  have h₁ := P.dual b.D b.ξ
  have h₂ := P.dual b.E b.ξ
  have h₃ := P.dual b.D b.η
  have h₄ := P.dual b.E b.η
  calc
    _ = (b.D P.ξ * P.D b.ξ + b.D P.η * P.E b.ξ) *
          (b.E P.ξ * P.D b.η + b.E P.η * P.E b.η) -
        (b.D P.ξ * P.D b.η + b.D P.η * P.E b.η) *
          (b.E P.ξ * P.D b.ξ + b.E P.η * P.E b.ξ) := by unfold jac; ring
    _ = 1 := by
      rw [← h₁,← h₂,← h₃,← h₄,b.values.1.1,b.values.1.2,b.values.2.1,b.values.2.2]
      ring

theorem jac_ne (P : Plane K H) : b.jac P ≠ 0 := by
  intro h
  have he := b.jac_inverse P
  rw [h,zero_mul] at he
  exact zero_ne_one he

end Coordinates

structure Parameters (K H : Type*) [Field K] [Field H] [Algebra K H] where
  basis : Coordinates K H
  ring : Subalgebra K H
  first : basis.ξ ∈ ring
  second : basis.η ∈ ring
  dx : ∀ a ∈ ring, basis.D a ∈ ring
  dy : ∀ a ∈ ring, basis.E a ∈ ring

namespace Parameters

variable (b : Parameters K H) (P : Plane K H)

def exceptionalJac : H := b.basis.ξ * b.basis.jac P

theorem exceptionalJac_ne : b.exceptionalJac P ≠ 0 :=
  mul_ne_zero b.basis.first_ne (b.basis.jac_ne P)

def residual (J x : H) (m : ℤ) := P.f / ((J⁻¹)^P.n * x^m)

def ResidualUnit (J x : H) (m : ℤ) : Prop :=
  residual P J x m ∈ b.ring ∧ (residual P J x m)⁻¹ ∈ b.ring

private def frame (J x : H) (m : ℤ) (hj : J ≠ 0) (hx : x ≠ 0) : Frame P where
  x := x
  hx := hx
  u := residual P J x m
  hu := div_ne_zero P.hf (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) (zpow_ne_zero _ hx))
  g := J⁻¹
  hg := inv_ne_zero hj
  m := m
  factor := by
    let a := (J⁻¹)^P.n
    let c := x^m
    have h : a*c ≠ 0 := mul_ne_zero (pow_ne_zero _ (inv_ne_zero hj)) (zpow_ne_zero _ hx)
    change P.f = a * (P.f / (a*c)) * c
    calc
      _ = (a*c) * (P.f / (a*c)) := by rw [mul_comm (a*c),div_mul_cancel₀ _ h]
      _ = _ := by ring

def transverse (m : ℤ) (h : b.ResidualUnit P (b.exceptionalJac P) b.basis.ξ m) :
    Transverse P where
  toFrame := frame P _ _ m (b.exceptionalJac_ne P) b.basis.first_ne
  R := b.ring
  δ := b.basis.D
  τ := b.basis.E
  commute := b.basis.commute
  dx := b.basis.values.1.1
  tx := b.basis.values.1.2
  x_mem := b.first
  u_mem := h.1
  inv_mem := h.2
  regδ := b.dx
  regτ := b.dy
  independent := b.basis.jac_ne P

def ordinary (h : b.ResidualUnit P (b.basis.jac P) 1 0) : Chart P where
  toFrame := frame P _ _ 0 (b.basis.jac_ne P) one_ne_zero
  R := b.ring
  X := b.basis.D
  Y := b.basis.E
  commute := b.basis.commute
  x_mem := b.ring.one_mem
  u_mem := h.1
  inv_mem := h.2
  regX := b.dx
  regY := b.dy
  logX := by
    change dlog b.basis.D 1 ∈ b.ring
    rw [dlog,Derivation.map_one_eq_zero,zero_div]
    exact b.ring.zero_mem
  logY := by
    change dlog b.basis.E 1 ∈ b.ring
    rw [dlog,Derivation.map_one_eq_zero,zero_div]
    exact b.ring.zero_mem
  independent := b.basis.jac_ne P

theorem ordinary_det (h : b.ResidualUnit P (b.basis.jac P) 1 0) :
    (b.ordinary P h).top 0 1 = 1 := by
  change ((b.basis.jac P)⁻¹ * ((1 : H) ^ (0 : ℤ))⁻¹) * (b.basis.jac P * 1) = 1
  rw [zpow_zero,inv_one,mul_one,mul_one,inv_mul_cancel₀ (b.basis.jac_ne P)]

theorem transverse_det (m : ℤ) (h : b.ResidualUnit P (b.exceptionalJac P) b.basis.ξ m) :
    (b.transverse P m h).chart.top 0 1 = 1 := by
  change ((b.exceptionalJac P)⁻¹ * (b.basis.ξ ^ (0 : ℤ))⁻¹) *
    ((b.basis.ξ * b.basis.D P.ξ * b.basis.E P.η -
      b.basis.ξ * b.basis.D P.η * b.basis.E P.ξ) * 1) = 1
  rw [zpow_zero,inv_one,mul_one,mul_one,mul_assoc b.basis.ξ,mul_assoc b.basis.ξ,← mul_sub]
  exact inv_mul_cancel₀ (b.exceptionalJac_ne P)

theorem proper (m : ℤ) (h : b.ResidualUnit P (b.exceptionalJac P) b.basis.ξ m)
    (hx : b.basis.ξ⁻¹ ∉ b.ring) : ¬ (b.transverse P m h).chart.vanishes 1 := by
  rintro ⟨y,hy,he⟩
  change (1 : H) = b.basis.ξ * y at he
  have e : y = b.basis.ξ⁻¹ := by
    apply mul_left_cancel₀ b.basis.first_ne
    rw [mul_inv_cancel₀ b.basis.first_ne,← he]
  exact hx (e ▸ (show y ∈ b.ring from hy))

end Parameters
end QHD.Log

#print axioms QHD.Log.Coordinates.jac_inverse
#print axioms QHD.Log.Parameters.transverse_det
#print axioms QHD.Log.Parameters.ordinary_det
#print axioms QHD.Log.Parameters.proper
