import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic

/-!
# A logarithmic connection from a rational power trivialization

If the nth tensor power of a rational frame corresponds to f, the
connection form in that frame is dlog(f)/n. At a divisor we write
f = g^n u x^m, where g changes frames, u is a unit and x is the
equation of the divisor. Twisting the frame by x^k changes the residue
by k, including when m is negative.
-/

noncomputable section

namespace QHD.Log

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def dlog (D : Derivation K F F) (x : F) : F := D x / x

theorem dlog_mul (D : Derivation K F F) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    dlog D (x*y) = dlog D x + dlog D y := by
  unfold dlog
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  field_simp
  <;> ring

theorem dlog_pow (D : Derivation K F F) {x : F} (hx : x ≠ 0) (n : ℕ) :
    dlog D (x ^ n) = (n : F) * dlog D x := by
  induction n with
  | zero => simp [dlog, D.map_one_eq_zero]
  | succ n ih =>
    rw [pow_succ,dlog_mul D (pow_ne_zero n hx) hx,ih,Nat.cast_succ]
    ring

theorem dlog_inv (D : Derivation K F F) {x : F} (hx : x ≠ 0) :
    dlog D x⁻¹ = -(dlog D x) := by
  have h := dlog_mul D (inv_ne_zero hx) hx
  rw [inv_mul_cancel₀ hx,show dlog D 1 = 0 by rw [dlog,D.map_one_eq_zero,zero_div]] at h
  exact eq_neg_of_add_eq_zero_left h.symm

theorem dlog_zpow (D : Derivation K F F) {x : F} (hx : x ≠ 0) (m : ℤ) :
    dlog D (x ^ m) = (m : F) * dlog D x := by
  cases m with
  | ofNat n => simpa using dlog_pow D hx n
  | negSucc n =>
    rw [zpow_negSucc, dlog_inv D (pow_ne_zero (n+1) hx),dlog_pow D hx]
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one, Nat.cast_succ]
    ring

/-- Rational coefficients are taken in the frame with nth power f.
The two commuting derivations are dual to dξ,dη. -/
structure Plane (K F : Type*) [Field K] [Field F] [Algebra K F] where
  ξ : F
  η : F
  D : Derivation K F F
  E : Derivation K F F
  dual : ∀ (X : Derivation K F F) (a : F), X a = X ξ * D a + X η * E a
  commute : ∀ a, D (E a) = E (D a)
  n : ℕ
  hn : (n : F) ≠ 0
  f : F
  hf : f ≠ 0

namespace Plane

variable (P : Plane K F)

def form (X : Derivation K F F) : F := dlog X P.f / (P.n : F)

def nabla (X : Derivation K F F) : F →ₗ[K] F where
  toFun a := X a + P.form X * a
  map_add' := by intros; rw [map_add,mul_add]; abel
  map_smul' := by
    intro k a
    change X (k • a) + P.form X * (k • a) = k • (X a + P.form X * a)
    rw [Derivation.map_smul,mul_smul_comm,smul_add]

theorem nabla_apply (X : Derivation K F F) (a : F) :
    P.nabla X a = X a + P.form X * a := rfl

theorem nabla_coords (X : Derivation K F F) (a : F) :
    P.nabla X a = X P.ξ * P.nabla P.D a + X P.η * P.nabla P.E a := by
  simp only [nabla_apply,form,dlog]
  rw [P.dual X a,P.dual X P.f]
  ring

def first : F →ₗ[K] F × F := (P.nabla P.D).prod (P.nabla P.E)

def second : (F × F) →ₗ[K] F :=
  (P.nabla P.D).comp (LinearMap.snd K F F) -
    (P.nabla P.E).comp (LinearMap.fst K F F)

theorem second_apply (a b : F) : P.second (a,b) = P.nabla P.D b - P.nabla P.E a := rfl

/-- For the closedness computation we use the identity
D(f) = n f A(D). This avoids a quotient rule for derivations. -/
theorem derivative (X : Derivation K F F) :
    X P.f = (P.n : F) * P.f * P.form X := by
  have hn := P.hn
  have hf := P.hf
  unfold form dlog
  field_simp <;> ring

theorem closed : P.D (P.form P.E) = P.E (P.form P.D) := by
  have h := P.commute P.f
  have hd : P.D (P.n : F) = 0 := by
    simpa only [map_natCast] using P.D.map_algebraMap (P.n : K)
  have he : P.E (P.n : F) = 0 := by
    simpa only [map_natCast] using P.E.map_algebraMap (P.n : K)
  rw [P.derivative P.E,P.derivative P.D] at h
  simp only [Derivation.leibniz,smul_eq_mul,hd,he,mul_zero,add_zero] at h
  rw [P.derivative P.D,P.derivative P.E] at h
  apply mul_left_cancel₀ (mul_ne_zero P.hn P.hf)
  linear_combination h

theorem flat (a : F) : P.second (P.first a) = 0 := by
  change P.nabla P.D (P.nabla P.E a) - P.nabla P.E (P.nabla P.D a) = 0
  simp only [nabla_apply,map_add,Derivation.leibniz,smul_eq_mul]
  rw [P.commute a,P.closed]
  ring

end Plane

/-- A local frame. Its tensor power is u x^m in the chosen rational
trivialization. For an ordinary chart one can use x = 1 and m = 0. -/
structure Frame (P : Plane K F) where
  x : F
  hx : x ≠ 0
  u : F
  hu : u ≠ 0
  g : F
  hg : g ≠ 0
  m : ℤ
  factor : P.f = g ^ P.n * u * x ^ m

namespace Frame

variable {P : Plane K F} (L : Frame P)

def scale (k : ℤ) : F := L.g * (L.x ^ k)⁻¹

def weight (k : ℤ) : F := (L.m : F) / (P.n : F) + (k : F)

def localForm (k : ℤ) (X : Derivation K F F) : F :=
  dlog X L.u / (P.n : F) + L.weight k * dlog X L.x

theorem scale_ne (k : ℤ) : L.scale k ≠ 0 :=
  mul_ne_zero L.hg (inv_ne_zero (zpow_ne_zero k L.hx))

theorem change_frame (k : ℤ) (X : Derivation K F F) :
    P.form X = dlog X (L.scale k) + L.localForm k X := by
  have hn := P.hn
  unfold Plane.form scale localForm weight
  rw [L.factor,dlog_mul X (mul_ne_zero (pow_ne_zero P.n L.hg) L.hu)
      (zpow_ne_zero L.m L.hx),dlog_mul X (pow_ne_zero P.n L.hg) L.hu,
    dlog_pow X L.hg,dlog_zpow X L.hx,dlog_mul X L.hg (inv_ne_zero (zpow_ne_zero k L.hx)),
    dlog_inv X (zpow_ne_zero k L.hx),dlog_zpow X L.hx]
  field_simp
  <;> ring

def localOp (k : ℤ) (X : Derivation K F F) (a : F) : F := X a + L.localForm k X * a

theorem transport (k : ℤ) (X : Derivation K F F) (a : F) :
    L.localOp k X (L.scale k * a) = L.scale k * P.nabla X a := by
  unfold localOp
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,Plane.nabla_apply,L.change_frame k X]
  have hs := L.scale_ne k
  unfold dlog
  field_simp
  <;> ring

end Frame
end QHD.Log

#print axioms QHD.Log.Plane.flat
#print axioms QHD.Log.Frame.change_frame
#print axioms QHD.Log.Frame.transport
