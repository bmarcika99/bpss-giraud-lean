import QHD.Log.FrameMatrix

/-! # The volume frame is the unit frame

The determinant identities of the common atlas supply both local
transition matrices for the structure sheaf. -/

noncomputable section

namespace QHD.Log.Places
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}
    {M : Type u} [AddCommGroup M] [Module R M]

theorem volume_apply (U : Places A) (p : U.Point) (b : Bool) (y : H) :
    Rows.volume P (U.chart p) b y = y := by
  have hd : (U.chart p).top 0 1 = 1 := by
    cases p with
    | inl i => exact A.det i.val
    | inr C => exact A.ordinaryDet C.val (U.ordinary C.property)
  change (U.chart p).top 0 y = y
  unfold Chart.top at hd ⊢
  rw [mul_one] at hd
  rw [← mul_assoc,hd,one_mul]

def volumeFrame (U : Places A) (j : R →+* H) (e : M ≃ₗ[R] R) :
    U.FrameMatrix j M (Rows.volume P) where
  size := 1
  col _ := e.symm 1
  coeff _ := e.toLinearMap
  reconstruct x := by
    change (∑ _ : Fin 1, e x • e.symm 1) = x
    rw [Fin.sum_univ_one]
    apply e.injective
    rw [map_smul,e.apply_symm_apply,smul_eq_mul,mul_one]
  vec _ := 1
  row _ := LinearMap.id
  expand y := by
    change (∑ _ : Fin 1, y • (1 : H)) = y
    rw [Fin.sum_univ_one,smul_eq_mul,mul_one]
  agree _ _ := by
    change j (e (e.symm 1)) = 1
    rw [e.apply_symm_apply,map_one]
  forward p b _ := by
    rw [volume_apply]
    exact (U.chart p).R.one_mem
  backward p _ := by
    refine ⟨1,0,(U.chart p).R.one_mem,(U.chart p).R.zero_mem,?_⟩
    intro y
    rw [volume_apply,one_mul,zero_mul,add_zero] <;> rfl

end QHD.Log.Places

#print axioms QHD.Log.Places.volume_apply
#print axioms QHD.Log.Places.volumeFrame
