import QHD.Log.NormalAction
import QHD.Log.AffineNormal
import QHD.Log.CartierOrders

/-! # Constructing the normal class on an affine SNC open

The Jacobian supplies v with coefficient 1 at the chosen branch and
coefficient 0 at the others. Then xᵢv is logarithmic on the entire
open. Its dual is evaluation on dxᵢ/xᵢ. Only agreement on the finite
columns of the field frame is required.
-/

noncomputable section

namespace QHD.Log
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [DecidableEq ι] {K R : Type u} [Field K] [CommRing R]
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H]
    {P : Plane K H} {a : RCycle ι} {A : Atlas P a} {U : Places A}
    {j : R →+* H} {i : ι}

theorem Places.Cartier.equation {I : Ideal R} (B : U.Cartier j i I)
    (hi : U.meets i) (hj : U.ScalarTest j) {s : R} (eq : ∀ t, t ∈ I ↔ s ∣ t) :
    ∃ u v : H, u ∈ (A.branch i).chart.R ∧ v ∈ (A.branch i).chart.R ∧
      u * v = 1 ∧ j s = (A.branch i).chart.x * u := by
  let C := (A.branch i).chart
  let p : U.Point := .inl ⟨i,hi⟩
  have hf : U.factor (basisCycle i) p = C.x⁻¹ := by
    change (C.x ^ (basisCycle i i))⁻¹ = C.x⁻¹
    simp [basisCycle]
  have hu := B.vanishing s ((eq s).mpr (dvd_refl _)) p
  rw [hf] at hu
  have hdiv (k : Fin B.size) : ∃ t, B.gen k = s * t := (eq _).mp (B.mem k)
  choose t ht using hdiv
  have hv (k : Fin B.size) : C.x * B.dual k ∈ C.R := by
    have e := B.poles k p
    rw [hf,inv_inv] at e
    exact e
  refine ⟨C.x⁻¹ * j s, ∑ k, j (t k) * (C.x * B.dual k),hu,
    Subalgebra.sum_mem C.R (fun k _ => C.R.mul_mem (hj.regular _ p) (hv k)),?_,?_⟩
  · rw [Finset.mul_sum]
    refine Eq.trans ?_ B.unit
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ht,map_mul]
    field_simp [C.hx]
  · rw [← mul_assoc,mul_inv_cancel₀ C.hx,one_mul]

variable [Fintype ι] [Algebra K R] {T N S : Type u}
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
    [AddCommGroup S] [Module R S]

namespace AffineNormal

variable {D : AffineNormal ι K R T N}

theorem Transverse.log_vector (h : D.Transverse) (i : ι) :
    ∃ v, D.normal (D.x i • v) = 0 ∧ D.x i ∣ D.fields v (D.x i) - 1 := by
  obtain ⟨v,hv⟩ := (D.mem_coefficients i 1).mp (by simp [h.full i])
  refine ⟨v,(D.kernel _).mpr ?_,?_⟩
  · intro k
    change D.x k ∣ D.jacobian (D.x i • v) k
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    by_cases e : k = i
    · subst k
      exact dvd_mul_right _ _
    · have a := hv k
      rw [if_neg e,sub_zero] at a
      exact dvd_mul_of_dvd_right a _
  · have a := hv i
    rw [if_pos rfl] at a
    exact a

variable (D : AffineNormal ι K R T N) (inc : S →ₗ[R] T)
    (m : U.FrameMatrix j S (Rows.fields P))

def MatchesColumns : Prop :=
  ∀ k z, j (D.fields (inc (m.col k)) z) = P.action (m.vec k) (j z)

theorem matches_all (h : D.MatchesColumns inc m) (s : S) (z : R) :
    j (D.fields (inc s) z) = P.action (m.eval s) (j z) := by
  let f : S →ₗ[R] R :=
    { toFun := fun x => D.fields (inc x) z
      map_add' := by intro x y; rw [map_add,map_add]; rfl
      map_smul' := by intro r x; rw [map_smul,map_smul]; rfl }
  change j (f s) = _
  rw [← Plane.atFunction_apply, ← m.reconstruct s]
  simp only [map_sum,map_smul,m.eval_smul,smul_eq_mul,map_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [m.eval_col,Plane.atFunction_apply]
  exact congrArg (fun x => j (m.coeff k s) * x) (h k z)

def logarithmicDual (P : Plane K H) (z : H) : (H × H) →ₗ[H] H :=
  z⁻¹ • P.atFunction z

theorem logarithmicDual_apply (z : H) (w : H × H) :
    logarithmicDual P z w = z⁻¹ * P.action w z := by
  change z⁻¹ * P.atFunction z w = _
  rw [Plane.atFunction_apply]

set_option maxHeartbeats 800000 in
theorem primitive (ht : D.Transverse) (ex : Function.Exact inc D.normal)
    (matchCols : D.MatchesColumns inc m) (hj : U.ScalarTest j)
    (hi : U.meets i) {I : Ideal R} (B : U.Cartier j i I)
    (eq : ∀ t, t ∈ I ↔ D.x i ∣ t) (loc : (A.branch i).chart.LocalValues j)
    (y : ∃ z ∈ (A.branch i).chart.R,
      (A.branch i).chart.X z = 0 ∧ (A.branch i).chart.Y z = 1) :
    ∃ (n : S) (l : (H × H) →ₗ[H] H), m.OnColumns l ∧
      (A.branch i).chart.vanishes ((A.branch i).chart.left 0 (m.eval n)) ∧
      (A.branch i).chart.vanishes ((A.branch i).chart.right 0 (m.eval n) - 1) ∧
      (A.branch i).chart.vanishes (l (m.eval n) - 1) := by
  let C := (A.branch i).chart
  let p : U.Point := .inl ⟨i,hi⟩
  obtain ⟨u,b,hu,hb,hub,eu⟩ := B.equation hi hj eq
  have hne : j (D.x i) ≠ 0 := by
    rw [eu]
    exact mul_ne_zero C.hx (left_ne_zero_of_mul_eq_one hub)
  have van (z : R) : C.vanishes (j (D.x i) * j z) := by
    refine ⟨u * j z,C.R.mul_mem hu (hj.regular _ p),?_⟩
    rw [eu,mul_assoc]
  obtain ⟨v,hv,w,hw⟩ := ht.log_vector i
  obtain ⟨n,hn⟩ := (ex _).mp hv
  let l := logarithmicDual P (j (D.x i))
  have hl : m.OnColumns l := by
    intro k
    have hlog := (D.kernel _).mp ((ex (inc (m.col k))).mpr ⟨m.col k,rfl⟩) i
    obtain ⟨z,hz⟩ := hlog
    refine ⟨z,?_⟩
    unfold l
    rw [logarithmicDual_apply,← matchCols k,hz,map_mul,inv_mul_cancel_left₀ hne]
  have act (z : R) : P.action (m.eval n) (j z) = j (D.x i) * j (D.fields v z) := by
    rw [← D.matches_all inc m matchCols,hn,map_smul]
    change j (D.x i * D.fields v z) = _
    rw [map_mul]
  have hc : C.vanishes (j (D.fields v (D.x i)) - 1) := by
    rw [← map_one j, ← map_sub, hw,map_mul]
    exact van w
  have hl' : l (m.eval n) = j (D.fields v (D.x i)) := by
    unfold l
    rw [logarithmicDual_apply,act,inv_mul_cancel_left₀ hne]
  have localAct (z : H) (hz : z ∈ C.R) : C.vanishes (P.action (m.eval n) z) := by
    apply loc.derivative _ hz
    intro s
    rw [act]
    exact van _
  obtain ⟨z,hz,hx,hy⟩ := y
  have actionEq := act (D.x i)
  rw [eu] at actionEq
  have res := Chart.normal_action (A.det i) (A.branch i).adapted localAct hz hx hy
    hu hb hub actionEq hc
  exact ⟨n,l,hl,res.1,res.2,by rw [hl']; exact hc⟩

end AffineNormal
end QHD.Log

#print axioms QHD.Log.Places.Cartier.equation
#print axioms QHD.Log.AffineNormal.primitive
