import QHD.Log.RegularChart

/-!
# Reduction along an exceptional component

In a chart adapted to x = 0, the normal logarithmic vector is dual,
under contraction with dlog(x) ∧ dy, to the second one-form dy. Hence
a normal class is represented by (a,b) with a in xR. The result below
computes its differential modulo xR, including the derivative of the
unit in a power trivialization.
-/

noncomputable section

namespace QHD.Log

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {P : Plane K F}

namespace Chart
variable (C : Chart P)

def vanishes (a : F) : Prop := ∃ b ∈ C.R, a = C.x * b

structure Adapted : Prop where
  euler : C.X C.x = C.x
  tangent : C.Y C.x = 0
  divisible : ∀ a ∈ C.R, C.vanishes (C.X a)

variable {C}

theorem vanishes.add {a b : F} (ha : C.vanishes a) (hb : C.vanishes b) :
    C.vanishes (a+b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u+v,C.R.add_mem hu hv,(mul_add _ _ _).symm⟩

theorem vanishes.sub {a b : F} (ha : C.vanishes a) (hb : C.vanishes b) :
    C.vanishes (a-b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u-v,C.R.sub_mem hu hv,(mul_sub _ _ _).symm⟩

theorem vanishes.mul {a b : F} (ha : C.vanishes a) (hb : b ∈ C.R) :
    C.vanishes (a*b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  exact ⟨u*b,C.R.mul_mem hu hb,mul_assoc _ _ _⟩

theorem Adapted.normal (A : C.Adapted) (k : ℤ) {b : F} (hb : b ∈ C.R) :
    C.vanishes (C.toFrame.localOp k C.X b - C.toFrame.weight k * b) := by
  have hn : (P.n : F)⁻¹ ∈ C.R :=
    C.scalar_mem ⟨(P.n : K)⁻¹,by rw [map_inv₀,map_natCast]⟩
  have hx : dlog C.X C.x = 1 := by rw [dlog,A.euler,div_self C.hx]
  have hu := ((A.divisible _ C.u_mem).mul C.inv_mem).mul hn
  have h := (A.divisible _ hb).add (hu.mul hb)
  unfold Frame.localOp Frame.localForm
  rw [hx,mul_one,add_mul,← add_assoc,add_sub_cancel_right]
  simpa only [dlog,div_eq_mul_inv] using h

theorem Adapted.tangential (A : C.Adapted) (k : ℤ) {a : F} (ha : C.vanishes a) :
    C.vanishes (C.toFrame.localOp k C.Y a) := by
  have hd : C.vanishes (C.Y a) := by
    obtain ⟨b,hb,rfl⟩ := ha
    refine ⟨C.Y b,C.regY b hb,?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,A.tangent,mul_zero,add_zero]
  unfold Frame.localOp
  rw [mul_comm _ a]
  exact hd.add (ha.mul (C.form_mem k C.Y C.regY C.logY))

theorem Adapted.residue (A : C.Adapted) (k : ℤ) (w : F × F)
    (hw : C.regular k w) (ha : C.vanishes (C.left k w)) :
    C.vanishes (C.top k (P.second w) - C.toFrame.weight k * C.right k w) := by
  rw [C.exterior,sub_right_comm]
  exact (A.normal k hw.2).sub (A.tangential k ha)

end Chart

/-- Transverse coordinate data before passing to the logarithmic basis.
In particular the operator x∂ₓ is constructed from an ordinary derivation. -/
structure Transverse (P : Plane K F) extends Frame P where
  R : Subalgebra K F
  δ : Derivation K F F
  τ : Derivation K F F
  commute : ∀ a, δ (τ a) = τ (δ a)
  dx : δ x = 1
  tx : τ x = 0
  x_mem : x ∈ R
  u_mem : u ∈ R
  inv_mem : u⁻¹ ∈ R
  regδ : ∀ a ∈ R, δ a ∈ R
  regτ : ∀ a ∈ R, τ a ∈ R
  independent : δ P.ξ * τ P.η - δ P.η * τ P.ξ ≠ 0

namespace Transverse
variable (U : Transverse P)

def chart : Chart P where
  toFrame := U.toFrame
  R := U.R
  X := U.x • U.δ
  Y := U.τ
  commute a := by
    change U.x * U.δ (U.τ a) = U.τ (U.x * U.δ a)
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,U.tx,mul_zero,add_zero,U.commute]
  x_mem := U.x_mem
  u_mem := U.u_mem
  inv_mem := U.inv_mem
  regX a h := U.R.mul_mem U.x_mem (U.regδ a h)
  regY := U.regτ
  logX := by
    change U.x * U.δ U.x / U.x ∈ U.R
    rw [U.dx,mul_one,div_self U.hx]
    exact U.R.one_mem
  logY := by
    rw [dlog,U.tx,zero_div]
    exact U.R.zero_mem
  independent := by
    change U.x * U.δ P.ξ * U.τ P.η - U.x * U.δ P.η * U.τ P.ξ ≠ 0
    rw [mul_assoc,mul_assoc,← mul_sub]
    exact mul_ne_zero U.hx U.independent

theorem adapted : U.chart.Adapted where
  euler := by
    change U.x * U.δ U.x = U.x
    rw [U.dx,mul_one]
  tangent := U.tx
  divisible a h := ⟨U.δ a,U.regδ a h,rfl⟩

end Transverse
end QHD.Log

#print axioms QHD.Log.Chart.Adapted.residue
#print axioms QHD.Log.Transverse.adapted
