import QHD.Log.DualDeterminant

/-! # Contraction by a dual logarithmic vector

A linear functional integral on the columns of the field matrix has
integral coefficients in every local dual frame. Contracting it with
a section of the determinant gives a regular field. If the functional
takes the value one on the normal class, this field lifts the desired
tangent coefficient. -/

noncomputable section

namespace QHD.Log
open QHD.Numerical

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}
    {M : Type u} [AddCommGroup M] [Module R M]

def contractDet (l : (H × H) →ₗ[H] H) (z : H) : H × H :=
  (z * l (0,1), -(z * l (1,0)))

namespace Chart

variable {C : Chart P} {l : (H × H) →ₗ[H] H}

def IntegralDual (C : Chart P) (l : (H × H) →ₗ[H] H) : Prop :=
  ∃ a b : H, a ∈ C.R ∧ b ∈ C.R ∧ ∀ v, l v = a * C.left 0 v + b * C.right 0 v

private theorem contract_coordinates (hd : C.top 0 1 = 1) {a b : H}
    (h : ∀ v, l v = a * C.left 0 v + b * C.right 0 v) (z : H) :
    C.left 0 (contractDet l z) = b * C.scalar 0 z ∧
    C.right 0 (contractDet l z) = -a * C.scalar 0 z := by
  have det : C.toFrame.scale 0 * (C.X P.ξ * C.Y P.η - C.X P.η * C.Y P.ξ) = 1 := by
    unfold top at hd
    rw [mul_one] at hd
    exact hd
  unfold contractDet
  rw [h (0,1),h (1,0)]
  constructor
  · simp only [left,right,coeff,scalar]
    linear_combination b * C.toFrame.scale 0 * z * det
  · simp only [left,right,coeff,scalar]
    linear_combination -a * C.toFrame.scale 0 * z * det

theorem IntegralDual.regular (e : C.IntegralDual l) (hd : C.top 0 1 = 1)
    {z : H} (hz : C.scalar 0 z ∈ C.R) : C.regular 0 (contractDet l z) := by
  obtain ⟨a,b,ha,hb,h⟩ := e
  obtain ⟨h₁,h₂⟩ := contract_coordinates hd h z
  rw [Chart.regular,h₁,h₂]
  exact ⟨C.R.mul_mem hb hz,C.R.mul_mem (C.R.neg_mem ha) hz⟩

theorem IntegralDual.tangent (e : C.IntegralDual l) (hd : C.top 0 1 = 1)
    {n : H × H} (hl : C.vanishes (C.left 0 n)) (hr : C.vanishes (C.right 0 n - 1))
    (hu : C.vanishes (l n - 1)) {z : H} (hz : C.scalar 0 z ∈ C.R) :
    C.vanishes (C.left 0 (contractDet l z) - C.scalar 0 z) := by
  obtain ⟨a,b,ha,hb,h⟩ := e
  have hb' : C.vanishes (b-1) := by
    apply vanishes_of_eq ((hu.sub (hl.mul ha)).sub (hr.mul hb))
    rw [h n]
    ring
  apply vanishes_of_eq (hb'.mul hz)
  rw [(contract_coordinates hd h z).1]
  ring

end Chart

namespace Places.FrameMatrix

variable (d : U.FrameMatrix j M (Rows.fields P))

/-- The functional need only be checked on the finite column family. -/
def OnColumns (l : (H × H) →ₗ[H] H) : Prop :=
  ∀ k, ∃ b : R, j b = l (d.vec k)

variable {d} {l : (H × H) →ₗ[H] H}

theorem OnColumns.integral (e : d.OnColumns l) (hj : U.ScalarTest j) (p : U.Point) :
    (U.chart p).IntegralDual l := by
  let C := U.chart p
  unfold OnColumns at e
  choose c hc using e
  have row (k : Fin d.size) : ∃ a b : H, a ∈ C.R ∧ b ∈ C.R ∧
      ∀ v, d.row k v = a * C.left 0 v + b * C.right 0 v := d.backward p k
  choose a b ha hb hr using row
  refine ⟨∑ k, j (c k) * a k,∑ k, j (c k) * b k,
    Subalgebra.sum_mem _ (fun k _ => C.R.mul_mem (hj.regular _ p) (ha k)),
    Subalgebra.sum_mem _ (fun k _ => C.R.mul_mem (hj.regular _ p) (hb k)),?_⟩
  intro v
  calc
    l v = l (∑ k, d.row k v • d.vec k) := congrArg l (d.expand v).symm
    _ = _ := by
      rw [map_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul,smul_eq_mul,hr k,hc k]
      change _ = l (d.vec k) * a k * C.left 0 v + l (d.vec k) * b k * C.right 0 v
      ring

theorem OnColumns.contract (e : d.OnColumns l) (hj : U.ScalarTest j)
    {z : H} (hz : U.fits (Rows.line P) 0 z) :
    U.fits (Rows.fields P) 0 (contractDet l z) := by
  intro p b
  have he := hz p true
  rw [U.factor_zero,one_mul] at he
  have hz' : (U.chart p).scalar 0 z ∈ (U.chart p).R := he
  have h := (e.integral hj p).regular (U.top_one p) hz'
  rw [U.factor_zero,one_mul]
  cases b
  · exact h.2
  · exact h.1

/-- The converse uses the second determinant coordinate of an adapted
pair. Thus the finite dual test is already forced by the old hypotheses. -/
theorem dual_of_pair (d : U.FrameMatrix j M (Rows.fields P)) (hj : U.ScalarTest j)
    {g : ComponentPair H} (hg : ∀ p : U.Point, g.Regular (U.chart p)) :
    ∃ l : (H × H) →ₗ[H] H, d.OnColumns l ∧ l g.n = g.q * g.det := by
  let l : (H × H) →ₗ[H] H :=
    g.q • (g.t.1 • LinearMap.snd H H H - g.t.2 • LinearMap.fst H H H)
  refine ⟨l,?_,rfl⟩
  intro k
  apply hj.descend
  intro p
  have h : (U.chart p).regular 0 (d.vec k) := ⟨d.forward p true k,d.forward p false k⟩
  have e := (hg p).second_mem h
  rw [Chart.top_formula (U.top_one p),zpow_zero,inv_one,one_mul] at e
  exact e

end Places.FrameMatrix
end QHD.Log

#print axioms QHD.Log.Chart.IntegralDual.tangent
#print axioms QHD.Log.Places.FrameMatrix.OnColumns.contract
#print axioms QHD.Log.Places.FrameMatrix.dual_of_pair
