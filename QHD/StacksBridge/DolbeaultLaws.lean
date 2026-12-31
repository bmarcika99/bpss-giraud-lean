import QHD.StacksBridge.DolbeaultCoefficients

/-! # Coordinate changes of smooth forms of antiholomorphic degree zero, one and two -/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 390000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [IsScalarTower ℝ ℂ E] [SMulCommClass ℂ ℝ E] [SMulCommClass ℝ ℂ E]

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F]

structure SmoothLaw (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] where
  pull : PlaneEnd → E →ₗ[ℂ] E
  ident : ∀ a, pull (ContinuousLinearMap.id ℂ CPlane) a = a
  comp : ∀ A B a, pull A (pull B a) = pull (B.comp A) a
  smooth : ∀ {A : CPlane → PlaneEnd} {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ A z → ContDiffAt ℝ ∞ a z →
      ContDiffAt ℝ ∞ (fun w => pull (A w) (a w)) z

def pullSmooth (R : SmoothLaw E) (g : CPlane → CPlane) (a : CPlane → E) (z : CPlane) : E :=
  R.pull (fderiv ℂ g z) (a (g z))

theorem pullSmooth_smooth (R : SmoothLaw E) {g : CPlane → CPlane} {a : CPlane → E} {z : CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a (g z)) :
    ContDiffAt ℝ ∞ (pullSmooth R g a) z :=
  R.smooth (holo_derivative hg) (ha.comp z (hg.restrict_scalars ℝ))

structure SmoothOperator (R : SmoothLaw E) (S : SmoothLaw F) where
  run : (CPlane → E) → CPlane → F
  germ : ∀ {a b : CPlane → E} {z : CPlane}, a =ᶠ[𝓝 z] b → run a z = run b z
  add : ∀ {a b : CPlane → E} {z : CPlane}, ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ b z →
    run (a + b) z = run a z + run b z
  smul : ∀ {a : CPlane → E} {z : CPlane},
    ContDiffAt ℝ ∞ a z → ∀ t : ℂ, run (t • a) z = t • run a z
  smooth : ∀ {a : CPlane → E} {z : CPlane}, ContDiffAt ℝ ∞ a z → ContDiffAt ℝ ∞ (run a) z
  natural : ∀ {g : CPlane → CPlane} {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ g z → ContDiffAt ℝ ∞ a (g z) →
    run (pullSmooth R g a) z = pullSmooth S g (run a) z

variable {R : FormLaw E}

def law0 (hR : Regular R) : SmoothLaw E where
  pull := R.pull
  ident := R.ident
  comp := R.comp
  smooth hA ha := action_smooth hR hA ha

def slope (R : FormLaw E) (A : PlaneEnd) (a : E × E) (v : CPlane) :=
  conj (A v).1 • R.pull A a.1 + conj (A v).2 • R.pull A a.2

def pairPull (R : FormLaw E) (A : PlaneEnd) : E × E →ₗ[ℂ] E × E where
  toFun a := (slope R A a axisX, slope R A a axisY)
  map_add' a b := by
    apply Prod.ext <;> simp only [slope, Prod.fst_add, Prod.snd_add, map_add, smul_add] <;> abel
  map_smul' t a := by
    apply Prod.ext <;> simp only [slope, Prod.smul_fst, Prod.smul_snd, map_smul,
      RingHom.id_apply] <;> module

theorem slope_comp (R : FormLaw E) (A B : PlaneEnd) (a : E × E) (v : CPlane) :
    slope R A (pairPull R B a) v = slope R (B.comp A) a v := by
  have he : B (A v) = (A v).1 • B axisX + (A v).2 • B axisY := by
    rw [← map_smul, ← map_smul, ← map_add, axes_expand]
  change slope R A (slope R B a axisX, slope R B a axisY) v = _
  simp only [slope, ContinuousLinearMap.comp_apply, he, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_add, map_mul, map_smul, R.comp]
  module

theorem conj_smooth {f : CPlane → ℂ} {z : CPlane} (h : ContDiffAt ℂ ∞ f z) :
    ContDiffAt ℝ ∞ (fun w => conj (f w)) z :=
  conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp z (h.restrict_scalars ℝ)

theorem slope_smooth (hR : Regular R) {A : CPlane → PlaneEnd} {a : CPlane → E × E}
    {z : CPlane} (hA : ContDiffAt ℂ ∞ A z) (ha : ContDiffAt ℝ ∞ a z) (v : CPlane) :
    ContDiffAt ℝ ∞ (fun w => slope R (A w) (a w) v) z := by
  have h := hA.clm_apply (contDiffAt_const (c := v))
  exact ((conj_smooth h.fst).smul (action_smooth hR hA ha.fst)).add
    ((conj_smooth h.snd).smul (action_smooth hR hA ha.snd))

def law1 (hR : Regular R) : SmoothLaw (E × E) where
  pull := pairPull R
  ident a := by
    change (slope R (ContinuousLinearMap.id ℂ CPlane) a axisX,
      slope R (ContinuousLinearMap.id ℂ CPlane) a axisY) = a
    simp [slope, axisX, axisY, R.ident]
  comp A B a := Prod.ext (slope_comp R A B a axisX) (slope_comp R A B a axisY)
  smooth hA ha := (slope_smooth hR hA ha axisX).prodMk (slope_smooth hR hA ha axisY)

def law2 (hR : Regular R) : SmoothLaw E where
  pull A := conj (jacC A) • R.pull A
  ident a := by
    change conj (jacC (ContinuousLinearMap.id ℂ CPlane)) • R.pull (ContinuousLinearMap.id ℂ CPlane) a = a
    simp [jacC, areaC, axisX, axisY, R.ident]
  comp A B a := by
    change conj (jacC A) • R.pull A (conj (jacC B) • R.pull B a) =
      conj (jacC (B.comp A)) • R.pull (B.comp A) a
    rw [map_smul, R.comp, jacC_comp, map_mul, mul_smul]
  smooth hA ha := (conj_smooth (jac_smooth hA)).smul (action_smooth hR hA ha)

end QHD.StacksBridge.HodgeComparison.Dolbeault
