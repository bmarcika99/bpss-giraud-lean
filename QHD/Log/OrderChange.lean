import QHD.Log.DivisorialSections

/-! # The first logarithmic differential and one extra order of vanishing -/

noncomputable section

namespace QHD.Log.Chart

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {P : Plane K F}
    (C : Chart P)

def scalar (k : ℤ) (z : F) : F := C.toFrame.scale k * z

theorem first_left (k : ℤ) (z : F) :
    C.left k (P.first z) = C.toFrame.localOp k C.X (C.scalar k z) := by
  change C.toFrame.scale k * (C.X P.ξ * P.nabla P.D z + C.X P.η * P.nabla P.E z) = _
  rw [← P.nabla_coords C.X]
  exact (C.toFrame.transport k C.X z).symm

theorem first_right (k : ℤ) (z : F) :
    C.right k (P.first z) = C.toFrame.localOp k C.Y (C.scalar k z) := by
  change C.toFrame.scale k * (C.Y P.ξ * P.nabla P.D z + C.Y P.η * P.nabla P.E z) = _
  rw [← P.nabla_coords C.Y]
  exact (C.toFrame.transport k C.Y z).symm

theorem first_regular (k : ℤ) (z : F) (hz : C.scalar k z ∈ C.R) :
    C.regular k (P.first z) := by
  unfold regular
  rw [C.first_left,C.first_right]
  exact ⟨C.R.add_mem (C.regX _ hz) (C.R.mul_mem (C.form_mem k C.X C.regX C.logX) hz),
    C.R.add_mem (C.regY _ hz) (C.R.mul_mem (C.form_mem k C.Y C.regY C.logY) hz)⟩

theorem scalar_step (k : ℤ) (z : F) :
    C.scalar (k+1) z ∈ C.R ↔ C.vanishes (C.scalar k z) := by
  have he : C.scalar k z = C.x * C.scalar (k+1) z := by
    unfold scalar Frame.scale
    rw [zpow_add₀ C.hx,zpow_one,mul_inv_rev]
    calc
      _ = C.x * C.x⁻¹ * (C.g * (C.x ^ k)⁻¹ * z) := by rw [mul_inv_cancel₀ C.hx,one_mul]
      _ = _ := by ring
  constructor
  · exact fun hz => ⟨_,hz,he⟩
  · rintro ⟨y,hy,ey⟩
    rw [mul_left_cancel₀ C.hx (he.symm.trans ey)]
    exact hy

theorem regular_step (k : ℤ) (w : F × F) :
    C.regular (k+1) w ↔ C.vanishes (C.left k w) ∧ C.vanishes (C.right k w) :=
  and_congr (C.scalar_step k (coeff P C.X w)) (C.scalar_step k (coeff P C.Y w))

theorem top_step (k : ℤ) (z : F) :
    C.top (k+1) z ∈ C.R ↔ C.vanishes (C.top k z) :=
  C.scalar_step k ((C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ) * z)

variable {C}

theorem vanishes.transport_scalar {b z y : F} (c : K)
    (h : C.vanishes (b - algebraMap K F c * z)) (e : C.vanishes (z - y)) :
    C.vanishes (b - c • y) := by
  rw [Algebra.smul_def]
  have g := h.add (e.mul (C.R.algebraMap_mem c))
  rw [show b - algebraMap K F c * y =
    (b - algebraMap K F c * z) + (z-y) * algebraMap K F c by ring]
  exact g

end QHD.Log.Chart

#print axioms QHD.Log.Chart.first_regular
#print axioms QHD.Log.Chart.regular_step
