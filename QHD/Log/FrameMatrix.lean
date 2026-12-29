import QHD.Log.AffineDualFrame

/-! # Constructing the rational map from a finite splitting

The two finite splittings live over the affine ring and the function
field respectively. Only their idempotent matrices must agree after
extension of scalars. This constructs, in particular, the injection of
sections into the rational space without a choice for each section. -/

noncomputable section

namespace QHD.Log.Places
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H} {a : RCycle ι}
    {A : Atlas P a} {U : Places A} {R : Type u} [CommRing R] {j : R →+* H}
    {V : Type w} [AddCommGroup V] [Module H V]
    {M : Type u} [AddCommGroup M] [Module R M]

structure FrameMatrix (U : Places A) (j : R →+* H) (M : Type u)
    [AddCommGroup M] [Module R M] (r : Rows P V) where
  size : ℕ
  col : Fin size → M
  coeff : Fin size → (M →ₗ[R] R)
  reconstruct : ∀ x : M, ∑ t, coeff t x • col t = x
  vec : Fin size → V
  row : Fin size → (V →ₗ[H] H)
  expand : ∀ y : V, ∑ t, row t y • vec t = y
  agree : ∀ s t, j (coeff s (col t)) = row s (vec t)
  forward : ∀ (p : U.Point) b t, r (U.chart p) b (vec t) ∈ (U.chart p).R
  backward : ∀ (p : U.Point) t, ∃ a b : H, a ∈ (U.chart p).R ∧ b ∈ (U.chart p).R ∧
    ∀ y, row t y = a * r (U.chart p) true y + b * r (U.chart p) false y

namespace FrameMatrix
variable {r : Rows P V} (d : U.FrameMatrix j M r)

def eval : M →+ V where
  toFun x := ∑ t, j (d.coeff t x) • d.vec t
  map_zero' := by simp
  map_add' x y := by simp only [map_add,add_smul,Finset.sum_add_distrib]

theorem eval_smul (a : R) (x : M) : d.eval (a • x) = j a • d.eval x := by
  change (∑ t, j (d.coeff t (a • x)) • d.vec t) =
    j a • ∑ t, j (d.coeff t x) • d.vec t
  simp only [map_smul,smul_eq_mul,map_mul,mul_smul,Finset.smul_sum]

theorem eval_col (s : Fin d.size) : d.eval (d.col s) = d.vec s := by
  change (∑ t, j (d.coeff t (d.col s)) • d.vec t) = _
  simp only [d.agree]
  exact d.expand _

theorem row_eval (s : Fin d.size) (x : M) :
    d.row s (d.eval x) = j (d.coeff s x) := by
  change d.row s (∑ t, j (d.coeff t x) • d.vec t) = _
  have h := congrArg (fun m => j (d.coeff s m)) (d.reconstruct x)
  simp only [map_sum,map_smul,smul_eq_mul,map_mul,d.agree] at h ⊢
  exact h

theorem injective (hj : Function.Injective j) : Function.Injective d.eval := by
  intro x y he
  have hc (s : Fin d.size) : d.coeff s x = d.coeff s y := by
    apply hj
    rw [← d.row_eval,← d.row_eval,he]
  exact (d.reconstruct x).symm.trans (by simp only [hc]; exact d.reconstruct y)

def dual : U.DualFrame j r d.eval where
  scalars := d.eval_smul
  size := d.size
  col := d.col
  row := d.row
  pairing t x := ⟨d.coeff t x,(d.row_eval t x).symm⟩
  expand y := by simp only [d.eval_col]; exact d.expand y
  forward p b t := by rw [d.eval_col]; exact d.forward p b t
  backward := d.backward

end FrameMatrix
end QHD.Log.Places

#print axioms QHD.Log.Places.FrameMatrix.injective
#print axioms QHD.Log.Places.FrameMatrix.dual
