import QHD.Log.GenericMinors
import QHD.Log.IntegralLogRows

/-! # The factors of the reduced exceptional divisor

The product of all the affine equations differs from the chart equation
by a unit. The ordinary charts have equation one. Both integrality
tests below are in the local subalgebra, including the inverse unit.
-/

noncomputable section

universe u v w

namespace QHD.Log.Volume

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {K R : Type u} [Field K] [CommRing R]
variable {H : Type w} [Field H] [Algebra K H] {j : R →+* H}
open QHD.Numerical
variable {ι : Type v} [Fintype ι] [DecidableEq ι] [Algebra ℚ K] [CharZero K]
    {M : Intersection ι} {d : PowerData K H M} {B : ParameterAtlas d}
    {V : Places B.atlas} {x : ι → R}

structure PrincipalData (B : ParameterAtlas d) (V : Places B.atlas) (j : R →+* H)
    (x : ι → R) where
  scalar : V.ScalarTest j
  ideal : ι → Ideal R
  cartier : ∀ i, V.Cartier j i (ideal i)
  equation : ∀ i t, t ∈ ideal i ↔ x i ∣ t
  fractions : ∀ p : V.Point, (V.chart p).LocalValues j

theorem product_factor (p : V.Point) :
    (∏ i : ι, (V.factor (basisCycle i) p)⁻¹) = (V.chart p).x := by
  classical
  cases p with
  | inl i =>
    rw [Finset.prod_eq_single i.val]
    · simp [Places.factor,Places.order]
    · intro k _ h
      simp [Places.factor,Places.order,basisCycle,Ne.symm h]
    · simp
  | inr C =>
    have e : C.val.x = 1 := by
      obtain ⟨b,hb⟩ := V.ordinary C.property
      rw [← hb] <;> rfl
    simp [Places.factor,Places.order,Places.chart,e]

theorem parameters (p : V.Point) :
    ∃ a : Coordinates K H, a.ξ ∈ (V.chart p).R ∧ a.η ∈ (V.chart p).R ∧
      (∀ z ∈ (V.chart p).R, a.D z ∈ (V.chart p).R) ∧
      (∀ z ∈ (V.chart p).R, a.E z ∈ (V.chart p).R) ∧
      (V.chart p).toFrame.scale 0 = ((V.chart p).x * a.jac d.plane)⁻¹ := by
  cases p with
  | inl i =>
    let b := B.exceptional i.val
    refine ⟨b.basis,b.first,b.second,b.dx,b.dy,?_⟩
    change (b.exceptionalJac d.plane)⁻¹ * (b.basis.ξ ^ (0 : ℤ))⁻¹ =
      (b.basis.ξ * b.basis.jac d.plane)⁻¹
    rw [zpow_zero,inv_one,mul_one] <;> rfl
  | inr C =>
    have aux (F : Chart d.plane) (h : F ∈ B.atlas.ordinary) :
        ∃ a : Coordinates K H, a.ξ ∈ F.R ∧ a.η ∈ F.R ∧ (∀ z ∈ F.R, a.D z ∈ F.R) ∧
          (∀ z ∈ F.R, a.E z ∈ F.R) ∧ F.toFrame.scale 0 = (F.x * a.jac d.plane)⁻¹ := by
      obtain ⟨b,rfl⟩ := h
      refine ⟨b.val.basis,b.val.first,b.val.second,b.val.dx,b.val.dy,?_⟩
      change (b.val.basis.jac d.plane)⁻¹ * ((1 : H) ^ (0 : ℤ))⁻¹ =
        (1 * b.val.basis.jac d.plane)⁻¹
      simp
    exact aux C.val (V.ordinary C.property)

theorem area_change (d : PowerData K H M) (a : Coordinates K H) (δ ε : Derivation K H H) :
    area d.coordinates δ ε = area a δ ε * a.jac d.plane :=
  determinant a δ ε d.coordinates.ξ d.coordinates.η

theorem jacobian_change (d : PowerData K H M) (a : Coordinates K H) (z t : H) :
    jacobian a z t = a.jac d.plane * jacobian d.coordinates z t := by
  have e := determinant d.coordinates a.D a.E z t
  unfold area at e
  rw [mul_comm (a.E z),mul_comm (a.E d.coordinates.ξ)] at e
  exact e

namespace PrincipalData

def row (d : PowerData K H M) (j : R →+* H) (r h z t : R) : H →ₗ[H] H :=
  (j h * jacobian d.coordinates (j z) (j t) * (j r)⁻¹) • LinearMap.id

variable (P : PrincipalData B V j x)
include P

theorem nonzero : j (∏ i, x i) ≠ 0 := by
  rw [map_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (P.cartier i).nonzero (P.equation i)

theorem product_unit (p : V.Point) :
    ∃ u v : H, u ∈ (V.chart p).R ∧ v ∈ (V.chart p).R ∧ u * v = 1 ∧
      j (∏ i, x i) = (V.chart p).x * u := by
  choose u v hu hv he hx using fun i => (P.cartier i).scaled_unit P.scalar (P.equation i) p
  refine ⟨∏ i, u i, ∏ i, v i, Subalgebra.prod_mem _ (fun i _ => hu i),
    Subalgebra.prod_mem _ (fun i _ => hv i),?_,?_⟩
  · rw [← Finset.prod_mul_distrib]
    simp only [he,Finset.prod_const_one]
  · rw [map_prod]
    simp only [hx,Finset.prod_mul_distrib,product_factor]

theorem forward (p : V.Point) (b : Bool) (δ ε : Derivation K H H)
    (regδ : ∀ z, δ (j z) ∈ (V.chart p).R) (regε : ∀ z, ε (j z) ∈ (V.chart p).R) :
    Rows.line d.plane (V.chart p) b (j (∏ i, x i) * area d.coordinates δ ε) ∈
      (V.chart p).R := by
  let C := V.chart p
  obtain ⟨a,hξ,hη,_,_,hs⟩ := parameters (V := V) p
  obtain ⟨u,v,hu,_,_,hx⟩ := P.product_unit p
  have hδ := (P.fractions p).preserves δ regδ
  have hε := (P.fractions p).preserves ε regε
  have ha : area a δ ε ∈ C.R := C.R.sub_mem (C.R.mul_mem (hδ _ hξ) (hε _ hη))
    (C.R.mul_mem (hε _ hξ) (hδ _ hη))
  change (V.chart p).toFrame.scale 0 * (j (∏ i, x i) * area d.coordinates δ ε) ∈ C.R
  rw [hs,hx,area_change d a]
  have e : ((V.chart p).x * a.jac d.plane)⁻¹ *
      ((V.chart p).x * u * (area a δ ε * a.jac d.plane)) = u * area a δ ε := by
    field_simp [(V.chart p).hx,a.jac_ne d.plane] <;> ring
  rw [e]
  exact C.R.mul_mem hu ha

theorem backward (p : V.Point) (h z t : R) :
    ∃ c e : H, c ∈ (V.chart p).R ∧ e ∈ (V.chart p).R ∧
      ∀ y, row d j (∏ i, x i) h z t y = c * Rows.line d.plane (V.chart p) true y +
        e * Rows.line d.plane (V.chart p) false y := by
  let C := V.chart p
  obtain ⟨a,_,_,hD,hE,hs⟩ := parameters (V := V) p
  obtain ⟨u,v,_,hv,he,hx⟩ := P.product_unit p
  have hu := left_ne_zero_of_mul_eq_one he
  have ev : v = u⁻¹ := mul_left_cancel₀ hu (he.trans (mul_inv_cancel₀ hu).symm)
  have rg := fun w => P.scalar.regular w p
  have ha : jacobian a (j z) (j t) ∈ C.R :=
    C.R.sub_mem (C.R.mul_mem (hD _ (rg z)) (hE _ (rg t)))
      (C.R.mul_mem (hD _ (rg t)) (hE _ (rg z)))
  refine ⟨j h * jacobian a (j z) (j t) * v,0,C.R.mul_mem (C.R.mul_mem (rg h) ha) hv,
    C.R.zero_mem,?_⟩
  intro y
  rw [zero_mul,add_zero]
  change j h * jacobian d.coordinates (j z) (j t) * (j (∏ i, x i))⁻¹ * y =
    j h * jacobian a (j z) (j t) * v * ((V.chart p).toFrame.scale 0 * y)
  rw [hs,hx,ev,jacobian_change d a]
  field_simp [hu,(V.chart p).hx,a.jac_ne d.plane] <;> ring

end PrincipalData
end QHD.Log.Volume
