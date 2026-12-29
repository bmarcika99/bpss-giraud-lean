import QHD.Log.AffineAxis
import QHD.Log.PrimitiveFromSNC

/-! # Dividing a twisted field at the generic point of a line

The lift of the polynomial coordinate may be unrelated to the chosen
second parameter. Likewise the ambient equation may differ from the
generic uniformizer by a unit.
-/

noncomputable section

namespace QHD.Log.Chart

variable {K H : Type*} [Field K] [Field H] [Algebra K H] {P : Plane K H}
    {C : Chart P} {v w : H × H} {a b d s t : H} {n : ℤ}

def Generator (C : Chart P) (n : ℤ) (d : H) : Prop :=
  ∃ r ∈ C.R, C.top n d * r = 1

theorem Generator.cancel (g : C.Generator n d)
    (h : C.vanishes (a * C.top n d)) : C.vanishes a := by
  obtain ⟨r,hr,er⟩ := g
  simpa only [mul_assoc,er,mul_one] using h.mul hr

theorem scaled_left (hd : C.top 0 1 = 1) (v : H × H) (n : ℤ) (d : H) :
    C.left n (d • v) = C.left 0 v * C.top n d := by
  rw [← show C.scalar 0 (coeff P C.X v) = C.left 0 v from rfl,← scalar_product hd]
  change C.toFrame.scale n * (C.X P.ξ * (d*v.1) + C.X P.η * (d*v.2)) = _
  unfold scalar coeff
  ring

theorem scaled_right (hd : C.top 0 1 = 1) (v : H × H) (n : ℤ) (d : H) :
    C.right n (d • v) = C.right 0 v * C.top n d := by
  rw [← show C.scalar 0 (coeff P C.Y v) = C.right 0 v from rfl,← scalar_product hd]
  change C.toFrame.scale n * (C.Y P.ξ * (d*v.1) + C.Y P.η * (d*v.2)) = _
  unfold scalar coeff
  ring

def Agrees (C : Chart P) (v w : H × H) (s : H) : Prop :=
  C.vanishes (C.left 0 v - s * C.left 0 w) ∧
  C.vanishes (C.right 0 v - s * C.right 0 w)

theorem Generator.compare (g : C.Generator n d) (hd : C.top 0 1 = 1)
    (hl : C.vanishes (C.left n (d • v) - C.left n ((s*d) • w)))
    (hr : C.vanishes (C.right n (d • v) - C.right n ((s*d) • w))) :
    C.Agrees v w s := by
  have hs : C.top n (s*d) = s * C.top n d := by
    rw [top_formula hd,top_formula hd]; ring
  rw [scaled_left hd,scaled_left hd,hs] at hl
  rw [scaled_right hd,scaled_right hd,hs] at hr
  constructor
  · apply g.cancel
    exact vanishes_of_eq hl (by ring)
  · apply g.cancel
    exact vanishes_of_eq hr (by ring)

theorem action_mem (hd : C.top 0 1 = 1) (hv : C.regular 0 v) (ha : a ∈ C.R) :
    P.action v a ∈ C.R := by
  rw [action_coordinates hd]
  exact C.R.sub_mem (C.R.mul_mem hv.2 (C.regX _ ha)) (C.R.mul_mem hv.1 (C.regY _ ha))

theorem action_vanishes (hd : C.top 0 1 = 1) (ad : C.Adapted)
    (hv : C.regular 0 v) (ha : C.vanishes a) : C.vanishes (P.action v a) := by
  obtain ⟨r,hr,rfl⟩ := ha
  have hx : P.action v C.x = C.right 0 v * C.x := by
    rw [action_coordinates hd,ad.euler,ad.tangent,mul_zero,sub_zero]
  refine ⟨P.action v r + r * C.right 0 v,
    C.R.add_mem (action_mem hd hv hr) (C.R.mul_mem hr hv.2),?_⟩
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx]
  ring

theorem Agrees.action (h : C.Agrees v w s) (hd : C.top 0 1 = 1) (ha : a ∈ C.R) :
    C.vanishes (P.action v a - s * P.action w a) := by
  rw [action_coordinates hd,action_coordinates hd]
  exact vanishes_of_eq ((h.2.mul (C.regX _ ha)).sub (h.1.mul (C.regY _ ha))) (by ring)

/-- Compare logarithmic derivatives of the same regular parameter.
Cancel its unit part only after using the Euler identity. -/
theorem Agrees.logarithmic (h : C.Agrees v w s) (hd : C.top 0 1 = 1) (ad : C.Adapted)
    {u r : H} (hu : u ∈ C.R) (hr : r ∈ C.R) (hur : u*r = 1)
    (e : P.action v (C.x*u) - s * P.action w (C.x*u) = (C.x*u)*t) :
    C.vanishes t := by
  have hx (y : H × H) : P.action y C.x = C.right 0 y * C.x := by
    rw [action_coordinates hd,ad.euler,ad.tangent,mul_zero,sub_zero]
  rw [Derivation.leibniz,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,hx,hx] at e
  have f : t = ((P.action v u - s * P.action w u) +
      (C.right 0 v - s * C.right 0 w)*u) * r := by
    apply mul_left_cancel₀ C.hx
    linear_combination -r * e - (C.x * t) * hur
  exact vanishes_of_eq (((h.action hd hu).add (h.2.mul hu)).mul hr) f

theorem vertical_action (hd : C.top 0 1 = 1) (ad : C.Adapted)
    (hv : C.regular 0 v) (hz : C.vanishes (C.left 0 v)) (ha : a ∈ C.R) :
    C.vanishes (P.action v a) := by
  rw [action_coordinates hd]
  exact vanishes_of_eq (((ad.divisible _ ha).mul hv.2).sub (hz.mul (C.regY _ ha))) (by ring)

variable {R : Type*} [CommRing R] [Algebra K R] {j : R →+* H} {x : R}

/-- The affine tangent coordinate detects the left residue by itself.
The chain rule kills the action on the affine ring. Localization then
kills it on a second parameter of the valuation ring. -/
theorem tangent_vanishes (hd : C.top 0 1 = 1) (loc : C.LocalValues j)
    (y : ∃ t ∈ C.R, C.X t = 0 ∧ C.Y t = 1)
    (L : AffineAxis K x) (δ : Derivation K R R) (hx : x ∣ δ x)
    (act : ∀ t, j (δ t) = P.action v (j t))
    (ker : ∀ t, L.proj t = 0 ↔ C.vanishes (j t)) (hz : L.proj (δ L.z) = 0) :
    C.vanishes (C.left 0 v) := by
  have h (r : R) : C.vanishes (P.action v (j r)) := by
    rw [← act,← ker,L.chain δ hx,hz,zero_mul]
  obtain ⟨t,ht,htx,hty⟩ := y
  have q := loc.derivative h ht
  rw [action_coordinates hd,htx,hty,mul_zero,mul_one,zero_sub] at q
  exact vanishes_of_eq (q.mul (C.R.neg_mem C.R.one_mem)) (by ring)

theorem normal_vanishes (hd : C.top 0 1 = 1) (ad : C.Adapted)
    (hv : C.regular 0 v) (hz : C.vanishes (C.left 0 v))
    {u r : H} (hu : u ∈ C.R) (hr : r ∈ C.R) (hur : u*r = 1)
    (e : P.action v (C.x*u) = (C.x*u)*b) (hb : C.vanishes b) :
    C.vanishes (C.right 0 v) := by
  have hx : P.action v C.x = C.right 0 v * C.x := by
    rw [action_coordinates hd,ad.euler,ad.tangent,mul_zero,sub_zero]
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hx] at e
  apply vanishes_of_eq (hb.sub ((vertical_action hd ad hv hz hu).mul hr))
  apply mul_left_cancel₀ C.hx
  linear_combination r * e + (C.x * (b - C.right 0 v)) * hur

end QHD.Log.Chart

#print axioms QHD.Log.Chart.Generator.compare
#print axioms QHD.Log.Chart.Agrees.logarithmic
#print axioms QHD.Log.Chart.tangent_vanishes
#print axioms QHD.Log.Chart.normal_vanishes
