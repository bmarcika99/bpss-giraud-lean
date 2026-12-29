import QHD.Log.PowerConnection

/-!
# Changes of logarithmic coordinates in dimension two

The local ring R is a K-subalgebra of the common function field F.
X,Y are commuting fields dual to the local coframe. A logarithmic field
preserves the principal ideal of x. We use divisibility of X(x),Y(x)
by x in R, the local criterion also used in resolutionorg/hironaka,
Hironaka/Algebra/Local/LogDeriv.lean (044d89c94558) and openai/math,
Resolution/Blowups/LogarithmicDerivation.lean (0a7d702ba75d).
Here the base field is K and the derivations act on the function field.
-/

noncomputable section

namespace QHD.Log

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {P : Plane K F}

structure Chart (P : Plane K F) extends Frame P where
  R : Subalgebra K F
  X : Derivation K F F
  Y : Derivation K F F
  commute : ∀ a, X (Y a) = Y (X a)
  x_mem : x ∈ R
  u_mem : u ∈ R
  inv_mem : u⁻¹ ∈ R
  regX : ∀ a ∈ R, X a ∈ R
  regY : ∀ a ∈ R, Y a ∈ R
  logX : dlog X x ∈ R
  logY : dlog Y x ∈ R
  independent : X P.ξ * Y P.η - X P.η * Y P.ξ ≠ 0

namespace Chart

variable (C : Chart P)

def coeff (P : Plane K F) (Z : Derivation K F F) (w : F × F) : F :=
  Z P.ξ * w.1 + Z P.η * w.2

def left (k : ℤ) (w : F × F) : F := C.toFrame.scale k * coeff P C.X w
def right (k : ℤ) (w : F × F) : F := C.toFrame.scale k * coeff P C.Y w

def top (k : ℤ) (h : F) : F :=
  C.toFrame.scale k * ((C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ) * h)

def regular (k : ℤ) (w : F × F) : Prop := C.left k w ∈ C.R ∧ C.right k w ∈ C.R

/-- The extra terms differentiating the coordinate change cancel by
commutativity on ξ and η. -/
theorem exterior (k : ℤ) (w : F × F) :
    C.top k (P.second w) =
      C.toFrame.localOp k C.X (C.right k w) - C.toFrame.localOp k C.Y (C.left k w) := by
  obtain ⟨a,b⟩ := w
  unfold top right left
  rw [C.toFrame.transport,C.toFrame.transport,P.second_apply]
  simp only [coeff,Plane.nabla_apply,map_add,Derivation.leibniz,smul_eq_mul]
  rw [C.commute P.ξ,C.commute P.η]
  have hc (Z : Derivation K F F) :
      P.form Z = Z P.ξ * P.form P.D + Z P.η * P.form P.E := by
    unfold Plane.form dlog
    rw [P.dual Z P.f]
    ring
  rw [hc C.X,hc C.Y,P.dual C.X a,P.dual C.X b,P.dual C.Y a,P.dual C.Y b]
  ring

theorem scalar_mem {a : F} (h : ∃ c : K, algebraMap K F c = a) : a ∈ C.R := by
  obtain ⟨c,rfl⟩ := h
  exact C.R.algebraMap_mem c

theorem weight_mem (k : ℤ) : C.toFrame.weight k ∈ C.R := by
  apply C.scalar_mem
  refine ⟨(C.m : K) / (P.n : K) + (k : K),?_⟩
  simp only [Frame.weight,map_add,map_div₀,map_intCast,map_natCast]

theorem form_mem (k : ℤ) (Z : Derivation K F F) (hz : ∀ a ∈ C.R, Z a ∈ C.R)
    (hx : dlog Z C.x ∈ C.R) : C.toFrame.localForm k Z ∈ C.R := by
  have hn : (P.n : F)⁻¹ ∈ C.R :=
    C.scalar_mem ⟨(P.n : K)⁻¹,by rw [map_inv₀,map_natCast]⟩
  unfold Frame.localForm
  rw [div_eq_mul_inv]
  exact C.R.add_mem (C.R.mul_mem (show dlog Z C.u ∈ C.R by
    rw [dlog,div_eq_mul_inv]
    exact C.R.mul_mem (hz _ C.u_mem) C.inv_mem) hn) (C.R.mul_mem (C.weight_mem k) hx)

theorem second_regular (k : ℤ) (w : F × F) (hw : C.regular k w) :
    C.top k (P.second w) ∈ C.R := by
  rw [C.exterior]
  exact C.R.sub_mem
    (C.R.add_mem (C.regX _ hw.2) (C.R.mul_mem (C.form_mem k C.X C.regX C.logX) hw.2))
    (C.R.add_mem (C.regY _ hw.1) (C.R.mul_mem (C.form_mem k C.Y C.regY C.logY) hw.1))

end Chart
end QHD.Log

#print axioms QHD.Log.Chart.exterior
#print axioms QHD.Log.Chart.second_regular
