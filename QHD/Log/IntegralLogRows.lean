import QHD.Log.NormalCorrection

/-! # The two changes of frame at a divisorial local ring

For an equation s the product of its value and the Cartier factor
is a unit at every place. This gives integrality of dlog(s).
Conversely an affine logarithmic field preserves the local ring and
the local equation, so both of its coefficients belong to that ring.
-/

noncomputable section

namespace QHD.Log
open QHD.Numerical

universe u v w

set_option maxHeartbeats 900000

variable {ι : Type v} [DecidableEq ι] {K R : Type u} [Field K] [CommRing R]
    {H : Type w} [Field H] [Algebra K H] {j : R →+* H} {P : Plane K H}
    {C : Chart P} {a : RCycle ι}

namespace Chart

theorem LocalValues.preserves (h : C.LocalValues j) (δ : Derivation K H H)
    (reg : ∀ t, δ (j t) ∈ C.R) (z : H) (hz : z ∈ C.R) : δ z ∈ C.R := by
  obtain ⟨s,t,ht,hi,e⟩ := h z hz
  have eq : δ z = (δ (j s) - z * δ (j t)) * (j t)⁻¹ := by
    rw [e,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp [ht] <;> ring
  rw [eq]
  exact C.R.mul_mem (C.R.sub_mem (reg s) (C.R.mul_mem hz (reg t))) hi

theorem integral_evaluation (hd : C.top 0 1 = 1) {s : H} (hs : s ∈ C.R) :
    C.IntegralDual (P.atFunction s) := by
  refine ⟨-C.Y s,C.X s,C.R.neg_mem (C.regY _ hs),C.regX _ hs,?_⟩
  intro v
  rw [Plane.atFunction_apply,action_coordinates hd]
  ring

theorem integral_logarithm (hd : C.top 0 1 = 1) {s : H}
    (hx : dlog C.X s ∈ C.R) (hy : dlog C.Y s ∈ C.R) :
    C.IntegralDual (AffineNormal.logarithmicDual P s) := by
  refine ⟨-dlog C.Y s,dlog C.X s,C.R.neg_mem hy,hx,?_⟩
  intro v
  change s⁻¹ * P.atFunction s v = _
  rw [Plane.atFunction_apply,action_coordinates hd]
  simp only [dlog,div_eq_mul_inv]
  ring

theorem log_of_product {x u z : H} (δ : Derivation K H H)
    (reg : ∀ b ∈ C.R, δ b ∈ C.R) (hu : u ∈ C.R) (hz : z ∈ C.R)
    (e : u * z = 1) (hx : x ≠ 0) (h : dlog δ x ∈ C.R) :
    dlog δ (x * u) ∈ C.R := by
  have ne := left_ne_zero_of_mul_eq_one e
  have inv : u⁻¹ = z := by
    apply mul_left_cancel₀ ne
    rw [mul_inv_cancel₀ ne,e]
  rw [dlog_mul δ hx ne]
  refine C.R.add_mem h ?_
  rw [dlog,div_eq_mul_inv,inv]
  exact C.R.mul_mem (reg u hu) hz

end Chart

variable [Algebra ℚ K] {A : Atlas P a} {U : Places A} {i : ι} {I : Ideal R}

namespace Places.Cartier

variable (c : U.Cartier j i I) (h : U.ScalarTest j)
    {s : R} (eq : ∀ t, t ∈ I ↔ s ∣ t)

include c eq in
theorem nonzero : j s ≠ 0 := by
  intro z
  have hz (t : Fin c.size) : j (c.gen t) * c.dual t = 0 := by
    obtain ⟨r,er⟩ := (eq _).mp (c.mem t)
    rw [er,map_mul,z,zero_mul,zero_mul]
  have e := c.unit
  simp only [hz,Finset.sum_const_zero] at e
  exact zero_ne_one e

include c h eq in
theorem scaled_unit (p : U.Point) :
    ∃ u v : H, u ∈ (U.chart p).R ∧ v ∈ (U.chart p).R ∧ u * v = 1 ∧
      j s = (U.factor (basisCycle i) p)⁻¹ * u := by
  let b := U.factor (basisCycle i) p
  have nb : b ≠ 0 := U.factor_ne _ _
  have split (t : Fin c.size) : ∃ r, c.gen t = s * r := (eq _).mp (c.mem t)
  choose r hr using split
  refine ⟨b * j s, ∑ t, j (r t) * (b⁻¹ * c.dual t),
    c.vanishing s ((eq s).mpr (dvd_refl _)) p,
    Subalgebra.sum_mem _ (fun t _ => (U.chart p).R.mul_mem (h.regular _ p) (c.poles t p)),
    ?_,(inv_mul_cancel_left₀ nb (j s)).symm⟩
  rw [Finset.mul_sum]
  refine Eq.trans ?_ c.unit
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hr,map_mul]
  field_simp [nb] <;> ring

include c h eq in
theorem integral (p : U.Point) :
    (U.chart p).IntegralDual (AffineNormal.logarithmicDual P (j s)) := by
  let C := U.chart p
  let m := U.order (basisCycle i) p
  obtain ⟨u,v,hu,hv,e,es⟩ := c.scaled_unit h eq p
  change j s = ((C.x ^ m)⁻¹)⁻¹ * u at es
  rw [inv_inv] at es
  have aux (δ : Derivation K H H) (reg : ∀ b ∈ C.R, δ b ∈ C.R)
      (hx : dlog δ C.x ∈ C.R) : dlog δ (j s) ∈ C.R := by
    rw [es]
    apply Chart.log_of_product (C := C) δ reg hu hv e (zpow_ne_zero m C.hx)
    rw [dlog_zpow δ C.hx]
    exact C.R.mul_mem (C.scalar_mem ⟨(m : K),map_intCast _ m⟩) hx
  exact Chart.integral_logarithm (U.top_one p) (aux C.X C.regX C.logX) (aux C.Y C.regY C.logY)

end Places.Cartier

namespace Chart

theorem regular_branch (hd : C.top 0 1 = 1) (ad : C.Adapted) {w : H × H}
    (reg : ∀ z ∈ C.R, P.action w z ∈ C.R)
    (y : ∃ t ∈ C.R, C.X t = 0 ∧ C.Y t = 1)
    {u v c : H} (hu : u ∈ C.R) (hv : v ∈ C.R) (e : u * v = 1)
    (hc : c ∈ C.R) (eq : P.action w (C.x * u) = (C.x * u) * c) :
    C.regular 0 w := by
  obtain ⟨t,ht,hx,hy⟩ := y
  constructor
  · have h := reg t ht
    rw [action_coordinates hd w t,hx,hy,mul_zero,mul_one,zero_sub] at h
    simpa only [neg_neg] using C.R.neg_mem h
  · have hδ : P.action w C.x = C.right 0 w * C.x := by
      rw [action_coordinates hd w C.x,ad.euler,ad.tangent,mul_zero,sub_zero]
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hδ] at eq
    have d : P.action w u = u * (c - C.right 0 w) := by
      apply mul_left_cancel₀ C.hx
      linear_combination eq
    have h := C.R.sub_mem hc (C.R.mul_mem (reg u hu) hv)
    rw [d,mul_right_comm u,e,one_mul,sub_sub_cancel] at h
    exact h

end Chart

variable [Fintype ι] [CharZero K] {M : Intersection ι}
    {d : PowerData K H M} {B : ParameterAtlas d} {V : Places B.atlas}

theorem ParameterAtlas.regular_ordinary {C : Chart d.plane} (h : C ∈ B.atlas.ordinary)
    {w : H × H} (reg : ∀ z ∈ C.R, d.plane.action w z ∈ C.R) : C.regular 0 w := by
  have hd := B.atlas.ordinaryDet C h
  obtain ⟨b,rfl⟩ := h
  let F := b.val.ordinary d.plane (B.regular _ b.property)
  have he (z : H) : d.plane.action w z =
      F.right 0 w * b.val.basis.D z - F.left 0 w * b.val.basis.E z :=
    Chart.action_coordinates hd w z
  have hx : d.plane.action w b.val.basis.ξ ∈ F.R := reg _ b.val.first
  have hy : d.plane.action w b.val.basis.η ∈ F.R := reg _ b.val.second
  rw [he,b.val.basis.values.1.1,b.val.basis.values.1.2,mul_one,mul_zero,sub_zero] at hx
  rw [he,b.val.basis.values.2.1,b.val.basis.values.2.2,mul_one,mul_zero,zero_sub] at hy
  exact ⟨by simpa only [neg_neg] using F.R.neg_mem hy,hx⟩

namespace AffineNormal

variable [Algebra K R] {T N : Type u} [AddCommGroup T] [Module R T]
    [AddCommGroup N] [Module R N] {D : AffineNormal ι K R T N}

/-- The only extra localization condition on the places concerns functions. -/
structure LocalEquations (D : AffineNormal ι K R T N) (V : Places B.atlas) (j : R →+* H) where
  scalar : V.ScalarTest j
  ideal : ι → Ideal R
  cartier : ∀ i, V.Cartier j i (ideal i)
  equation : ∀ i t, t ∈ ideal i ↔ D.x i ∣ t
  fractions : ∀ p : V.Point, (V.chart p).LocalValues j

namespace LocalEquations
variable (L : D.LocalEquations (B := B) V j)
include L

theorem nonzero (i : ι) : j (D.x i) ≠ 0 :=
  (L.cartier i).nonzero (L.equation i)

theorem regular {v : T} (hv : D.normal v = 0) {w : H × H}
    (act : ∀ z, j (D.fields v z) = d.plane.action w (j z)) (p : V.Point) :
    (V.chart p).regular 0 w := by
  have reg := (L.fractions p).preserves (d.plane.action w)
    (fun z => (act z) ▸ L.scalar.regular (D.fields v z) p)
  cases p with
  | inl i =>
    obtain ⟨u,t,hu,ht,e,es⟩ := (L.cartier i.val).equation i.property L.scalar (L.equation i.val)
    obtain ⟨r,hr⟩ := (D.kernel v).mp hv i.val
    refine Chart.regular_branch (B.atlas.det i.val) (B.atlas.branch i.val).adapted reg
      (B.second_parameter i.val) hu ht e (L.scalar.regular r (.inl i)) ?_
    have he := act (D.x i.val)
    rw [hr,map_mul,es] at he
    exact he.symm
  | inr C => exact ParameterAtlas.regular_ordinary (B := B) (V.ordinary C.property) reg

theorem integral (s : CotangentSplitting D.fields)
    (p : V.Point) (t : Fin s.size ⊕ ι) :
    (V.chart p).IntegralDual (NormalLift.dual s d.plane j t) := by
  cases t with
  | inl k => exact Chart.integral_evaluation (V.top_one p) (L.scalar.regular (s.z k) p)
  | inr i => exact (L.cartier i).integral L.scalar (L.equation i) p

end LocalEquations
end AffineNormal
end QHD.Log

#print axioms QHD.Log.Chart.LocalValues.preserves
#print axioms QHD.Log.Places.Cartier.scaled_unit
#print axioms QHD.Log.Places.Cartier.integral
#print axioms QHD.Log.AffineNormal.LocalEquations.regular
#print axioms QHD.Log.AffineNormal.LocalEquations.integral
