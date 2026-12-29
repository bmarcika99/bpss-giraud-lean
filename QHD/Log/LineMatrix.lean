import QHD.Log.VolumeOrders
import QHD.Log.FrameMatrix

/-! # A rational frame for the reduced inverse canonical line

The affine input is an identification with the dual of the second
exterior power after dividing the pairing by the product of the local
equations. The resulting identity uses the undivided pairing.
-/

noncomputable section

universe u v w

namespace QHD.Log.Volume

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
variable {H : Type w} [Field H] [Algebra K H] {j : R →+* H}
open QHD.Numerical
variable {ι : Type v} [Fintype ι] [DecidableEq ι] [Algebra ℚ K] [CharZero K]
    {M : Intersection ι} {d : PowerData K H M} {B : ParameterAtlas d}
    {V : Places B.atlas} {x : ι → R}

variable {L : Type u} [AddCommGroup L] [Module R L]

theorem value_of_columns (m : V.FrameMatrix j L (Rows.line d.plane)) (g : L →ₗ[R] R)
    (r : R) (z : H) (cols : ∀ t, j (r * g (m.col t)) = m.vec t * z) (l : L) :
    j (r * g l) = m.eval l * z := by
  calc
    _ = j (r * g (∑ t, m.coeff t l • m.col t)) := by rw [m.reconstruct]
    _ = (∑ t, j (m.coeff t l) * m.vec t) * z := by
      rw [map_sum,Finset.mul_sum,map_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_smul,smul_eq_mul,mul_left_comm r,map_mul,cols,mul_assoc]
    _ = _ := rfl

namespace PrincipalData

variable (P : PrincipalData B V j x)

include P in
theorem matrix [IsDomain R] [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)]
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (e : L ≃ₗ[R] Bivectors K R) :
    ∃ m : V.FrameMatrix j L (Rows.line d.plane), ∀ l a b,
      j ((∏ i, x i) * e l (differentials K a b)) =
        m.eval l * jacobian d.coordinates (j a) (j b) := by
  classical
  obtain ⟨s⟩ := exists_splitting (K := K) (R := R)
  obtain ⟨h,hh⟩ := half K R
  obtain ⟨Δ,hΔ⟩ := lift_fields s fr base
  have hh' : j h + j h = 1 := by rw [← map_add,hh,map_one]
  let I := Fin s.size × Fin s.size
  let E : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let r := ∏ i, x i
  have nr : j r ≠ 0 := P.nonzero
  let g (a b : R) : L →ₗ[R] R :=
    { toFun := fun l => e l (differentials K a b)
      map_add' := by intro l l'; rw [map_add,LinearMap.add_apply]
      map_smul' := by intro c l; rw [map_smul,LinearMap.smul_apply] <;> rfl }
  let col (t : I) := e.symm (minor s t)
  let c (t : I) := h • g (s.z t.1) (s.z t.2)
  let vec (t : I) := j r * area d.coordinates (Δ t.1) (Δ t.2)
  let f (t : I) := row d j r h (s.z t.1) (s.z t.2)
  have recOn (l : L) : (∑ t : I, c t l • col t) = l := by
    apply e.injective
    simp only [map_sum,map_smul,col,LinearEquiv.apply_symm_apply]
    exact reconstruction s h hh (e l)
  have rational (y : H) : (∑ t : I, f t y • vec t) = y := by
    refine Eq.trans ?_ ((congrArg (fun z : H => z * y)
      (sum_one s Δ hΔ fr base d.coordinates (j h) hh')).trans (one_mul y))
    change (∑ t : I, f t y • vec t) = (∑ t : Fin s.size × Fin s.size,
      j h * jacobian d.coordinates (j (s.z t.1)) (j (s.z t.2)) *
        area d.coordinates (Δ t.1) (Δ t.2)) * y
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    change j h * jacobian d.coordinates (j (s.z t.1)) (j (s.z t.2)) * (j r)⁻¹ * y *
      (j r * area d.coordinates (Δ t.1) (Δ t.2)) = _
    field_simp [nr] <;> ring
  have minors (t : I) (a b : R) :
      j (g a b (col t)) = area d.coordinates (Δ t.1) (Δ t.2) *
        jacobian d.coordinates (j a) (j b) := by
    change j (e (e.symm (minor s t)) (differentials K a b)) = _
    rw [LinearEquiv.apply_symm_apply,minor_differentials,map_sub,map_mul,map_mul,
      ← hΔ,← hΔ,← hΔ,← hΔ]
    exact determinant d.coordinates _ _ _ _
  have agree (k t : I) : j (c k (col t)) = f k (vec t) := by
    change j (h * g (s.z k.1) (s.z k.2) (col t)) =
      j h * jacobian d.coordinates (j (s.z k.1)) (j (s.z k.2)) * (j r)⁻¹ *
        (j r * area d.coordinates (Δ t.1) (Δ t.2))
    rw [map_mul,minors]
    field_simp [nr] <;> ring
  have reg (p : V.Point) (i : Fin s.size) (z : R) : Δ i (j z) ∈ (V.chart p).R := by
    rw [hΔ]
    exact P.scalar.regular _ p
  let m : V.FrameMatrix j L (Rows.line d.plane) :=
    { size := Fintype.card I
      col := fun t => col (E t)
      coeff := fun t => c (E t)
      reconstruct := fun l => (E.sum_comp (fun t => c t l • col t)).trans (recOn l)
      vec := fun t => vec (E t)
      row := fun t => f (E t)
      expand := fun y => (E.sum_comp (fun t => f t y • vec t)).trans (rational y)
      agree := fun k t => agree (E k) (E t)
      forward := fun p b t => P.forward p b _ _ (reg p (E t).1) (reg p (E t).2)
      backward := fun p t => P.backward p h (s.z (E t).1) (s.z (E t).2) }
  refine ⟨m,fun l a b => value_of_columns m (g a b) r
    (jacobian d.coordinates (j a) (j b)) ?_ l⟩
  intro t
  change j (r * g a b (col (E t))) = vec (E t) * _
  unfold vec
  rw [map_mul,minors,mul_assoc]

end PrincipalData
end QHD.Log.Volume
