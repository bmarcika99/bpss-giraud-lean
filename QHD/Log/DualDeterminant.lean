import QHD.Log.VolumeFrame
import QHD.Log.ComponentCoordinates

/-! # Constructing the dual determinant from the finite projective presentation

For every generator of L, lift its coefficient relative to the chosen
generator on the component. The same linear combination of the dual rows
gives the inverse determinant modulo the component, with no division by a
section that could vanish elsewhere. -/

noncomputable section

namespace QHD.Log.Places
open QHD.Numerical

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}
    {M : Type u} [AddCommGroup M] [Module R M]

theorem top_one (U : Places A) (p : U.Point) : (U.chart p).top 0 1 = 1 := by
  cases p with
  | inl i => exact A.det i.val
  | inr C => exact A.ordinaryDet C.val (U.ordinary C.property)

theorem regular_zero {y : H × H} (hy : U.fits (Rows.fields P) 0 y) (p : U.Point) :
    (U.chart p).regular 0 y := by
  apply (Rows.fields_test _ _ _).mp
  intro b
  have h := hy p b
  rw [U.factor_zero] at h
  simpa only [zpow_zero,inv_one] using h

/-- All places are tested for regularity, but only i is used to
normalize the two fields. -/
def HasPair (U : Places A) (i : ι) : Prop :=
  ∃ B : ComponentPair H, (∀ p : U.Point, B.Regular (U.chart p)) ∧
    (U.meets i → B.Adapted (A.branch i).chart)

theorem missing {i : ι} (h : ¬ U.meets i) : U.HasPair i := by
  refine ⟨⟨0,0,0⟩,?_,fun hi => (h hi).elim⟩
  intro p
  have hz : (U.chart p).regular 0 0 := by
    apply (Rows.fields_test _ _ _).mp
    intro b
    rw [map_zero,mul_zero]
    exact (U.chart p).R.zero_mem
  refine ⟨U.top_one p,hz,hz,?_⟩
  change (0 : H) * _ ∈ (U.chart p).R
  rw [zero_mul]
  exact (U.chart p).R.zero_mem

private theorem sum_vanishes {C : Chart P} {n : ℕ} (f : Fin n → H)
    (h : ∀ t, C.vanishes (f t)) : C.vanishes (∑ t, f t) := by
  have he (t : Fin n) : ∃ a ∈ C.R, f t = C.x * a := h t
  choose a ha ea using he
  refine ⟨∑ t, a t,Subalgebra.sum_mem _ (fun t _ => ha t),?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => ea t

namespace FrameMatrix
variable (d : U.FrameMatrix j M (Rows.line P))

private theorem row_regular (p : U.Point) (t : Fin d.size) :
    d.row t ((U.chart p).toFrame.scale 0)⁻¹ ∈ (U.chart p).R := by
  obtain ⟨a,b,ha,hb,h⟩ := d.backward p t
  rw [h]
  change a * ((U.chart p).toFrame.scale 0 * ((U.chart p).toFrame.scale 0)⁻¹) +
    b * ((U.chart p).toFrame.scale 0 * ((U.chart p).toFrame.scale 0)⁻¹) ∈ (U.chart p).R
  rw [mul_inv_cancel₀ (U.chart p).scale_zero_ne,mul_one,mul_one]
  exact (U.chart p).R.add_mem ha hb

def dualValue (s : Fin d.size → R) : H := ∑ t, j (s t) * d.row t 1

theorem dual_value_mul (s : Fin d.size → R) (z : H) :
    d.dualValue s * z = ∑ t, j (s t) * d.row t z := by
  unfold dualValue
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h : d.row t z = z * d.row t 1 := by
    simpa only [smul_eq_mul,mul_one] using map_smul (d.row t) z (1 : H)
  rw [h]
  ring

theorem dual_regular (s : Fin d.size → R) (hj : U.ScalarTest j) (p : U.Point) :
    d.dualValue s * ((U.chart p).toFrame.scale 0)⁻¹ ∈ (U.chart p).R := by
  rw [d.dual_value_mul]
  exact Subalgebra.sum_mem _ fun t _ =>
    (U.chart p).R.mul_mem (hj.regular (s t) p) (d.row_regular p t)

theorem dual_unit (s : Fin d.size → R) (p : U.Point) (z : H)
    (hs : ∀ t, (U.chart p).vanishes
      (j (s t)*z - (U.chart p).scalar 0 (d.vec t))) :
    (U.chart p).vanishes (d.dualValue s * ((U.chart p).toFrame.scale 0)⁻¹ * z - 1) := by
  let C := U.chart p
  let a := C.toFrame.scale 0
  have he : (∑ t, d.row t a⁻¹ * d.vec t) = a⁻¹ := d.expand a⁻¹
  have one : (∑ t, C.scalar 0 (d.vec t) * d.row t a⁻¹) = 1 := by
    calc
      _ = a * (∑ t, d.row t a⁻¹ * d.vec t) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        change a * d.vec t * d.row t a⁻¹ = _
        ring
      _ = 1 := by rw [he]; exact mul_inv_cancel₀ C.scale_zero_ne
  have hv := sum_vanishes (C := C)
    (fun t => (j (s t)*z - C.scalar 0 (d.vec t)) * d.row t a⁻¹)
    (fun t => (hs t).mul (d.row_regular p t))
  simp only [sub_mul,Finset.sum_sub_distrib,one] at hv
  change C.vanishes (d.dualValue s * a⁻¹ * z - 1)
  rw [d.dual_value_mul,Finset.sum_mul]
  have comm : (∑ t, j (s t) * d.row t a⁻¹ * z) = ∑ t, j (s t) * z * d.row t a⁻¹ := by
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [comm]
  exact hv

theorem pair_of_columns {i : ι} (hi : U.meets i) (hj : U.ScalarTest j)
    (t n : H × H) (ht : U.fits (Rows.fields P) 0 t) (hn : U.fits (Rows.fields P) 0 n)
    (hl : (A.branch i).chart.vanishes ((A.branch i).chart.left 0 n))
    (hr : (A.branch i).chart.vanishes ((A.branch i).chart.right 0 n - 1))
    (coeff : ∀ k, ∃ s : R, (A.branch i).chart.vanishes
      (j s * (A.branch i).chart.left 0 t - (A.branch i).chart.scalar 0 (d.vec k))) :
    U.HasPair i := by
  choose c hc using coeff
  let B : ComponentPair H := ⟨t,n,d.dualValue c⟩
  have reg (p : U.Point) : B.Regular (U.chart p) :=
    ⟨U.top_one p,regular_zero ht p,regular_zero hn p,d.dual_regular c hj p⟩
  refine ⟨B,reg,fun _ => ⟨hl,hr,?_⟩⟩
  let C := (A.branch i).chart
  let p : U.Point := .inl ⟨i,hi⟩
  have h : B.Regular C := reg p
  have hd : C.vanishes (C.scalar 0 B.det - C.left 0 t) := by
    change C.vanishes (C.scalar 0 (wedge t n) - C.left 0 t)
    rw [Chart.wedge_formula h.unitTop]
    apply Chart.vanishes_of_eq ((hr.mul h.tangent.1).sub (hl.mul h.tangent.2))
    change C.left 0 t * C.right 0 n - C.right 0 t * C.left 0 n - C.left 0 t =
      (C.right 0 n - 1) * C.left 0 t - C.left 0 n * C.right 0 t
    ring
  have hu : C.vanishes (B.q * (C.toFrame.scale 0)⁻¹ * C.left 0 t - 1) :=
    d.dual_unit c p (C.left 0 t) hc
  change C.vanishes (B.q * B.det - 1)
  rw [← h.dual_det]
  have he := (hd.mul h.dual).add hu
  rw [mul_comm (_ - _),mul_sub,sub_add_sub_cancel] at he
  exact he

end FrameMatrix
end QHD.Log.Places

#print axioms QHD.Log.Places.FrameMatrix.dual_unit
#print axioms QHD.Log.Places.FrameMatrix.pair_of_columns
