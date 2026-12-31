import QHD.StacksBridge.DolbeaultPrimitives

/-! # Local Dolbeault primitives bounded in the uniform norm

Write X, Y for the two antiholomorphic derivatives and T₁, T₂ for the
two disk operators. On inner discs solve the closed pair (a,b) by
T₂(χ b + (Yχ) T₁ a). Here χ depends only on the second coordinate.
The derivative falls on the fixed cutoff. No bound on a derivative of
the input is needed for either positive degree.
-/

noncomputable section

namespace QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 400000

open Set Filter Complex
open scoped Topology ContDiff ComplexConjugate

theorem diskPrimitive_bound (v z : CPlane) {f : CPlane → ℂ} {M : ℝ}
    (h : ∀ w, ‖f w‖ ≤ M) : ‖diskPrimitive v f z‖ ≤ M := by
  have hp : 0 < period := mul_pos (by norm_num) Real.pi_pos
  have h₁ (r : ℝ) : ‖avg period (kernelIntegrand v f) (z,r)‖ ≤ M * period := by
    have e : M * |period - 0| = M * period := by rw [sub_zero,abs_of_pos hp]
    rw [← e]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    change ‖conj (phase t) • f (orbit v z r t)‖ ≤ M
    rw [norm_smul,Complex.norm_conj,phase_norm,one_mul]
    exact h _
  have h₂ : ‖disk v f z‖ ≤ M * period * |(1 : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => h₁ r)
  have he : ‖disk v f z‖ ≤ period * M := by
    simpa only [sub_zero,abs_one,mul_one,mul_comm M period] using h₂
  change ‖(-(period : ℂ)⁻¹) • disk v f z‖ ≤ M
  rw [norm_smul,norm_neg,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_le_iff₀ hp]
  exact he

theorem diskPrimitive_congr (v z : CPlane) {f g : CPlane → ℂ}
    (h : ∀ r t, f (orbit v z r t) = g (orbit v z r t)) :
    diskPrimitive v f z = diskPrimitive v g z := by
  have e : disk v f z = disk v g z := by
    apply intervalIntegral.integral_congr
    intro r _
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (fun w : ℂ => conj (phase t) • w) (h r t)
  exact congrArg (fun w : ℂ => (-(period : ℂ)⁻¹) • w) e

def pairIntegrand (χ a b : CPlane → ℂ) : CPlane → ℂ :=
  (fun w => χ w • b w) + (fun w => bar axisY χ w • diskPrimitive axisX a w)

def pairPrimitive (χ a b : CPlane → ℂ) : CPlane → ℂ :=
  diskPrimitive axisY (pairIntegrand χ a b)

variable {χ a b : CPlane → ℂ}

theorem pairPrimitive_bound (z : CPlane) {M C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ w, ‖χ w‖ ≤ 1) (hd : ∀ w, ‖bar axisY χ w‖ ≤ C)
    (ha : ∀ w, ‖a w‖ ≤ M) (hb : ∀ w, ‖b w‖ ≤ M) :
    ‖pairPrimitive χ a b z‖ ≤ M + C * M := by
  apply diskPrimitive_bound
  intro w
  refine (norm_add_le (χ w • b w) (bar axisY χ w • diskPrimitive axisX a w)).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (hc w) (norm_nonneg _)).trans (by rw [one_mul]; exact hb w))
    (mul_le_mul (hd w) (diskPrimitive_bound axisX w ha) (norm_nonneg _) hC)

theorem pairIntegrand_smooth (hc : ContDiff ℝ ∞ χ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (pairIntegrand χ a b) := by
  have hd : ContDiff ℝ ∞ (bar axisY χ) :=
    contDiff_iff_contDiffAt.mpr fun _ => bar_smooth _ hc.contDiffAt
  exact (hc.smul hb).add (hd.smul (solve_smooth axisX ha))

theorem pairPrimitive_smooth (hc : ContDiff ℝ ∞ χ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (pairPrimitive χ a b) :=
  solve_smooth axisY (pairIntegrand_smooth hc ha hb)

theorem bar_pairIntegrand (w : CPlane)
    (hc : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hx : ∀ v, bar axisX χ v = 0)
    (closed : χ w ≠ 0 → bar axisX b w = bar axisY a w)
    (boundary : bar axisY χ w ≠ 0 → ∀ t, a (orbit axisX w 1 t) = 0) :
    bar axisX (pairIntegrand χ a b) w = bar axisY (fun p => χ p • a p) w := by
  have hd := bar_smooth axisY (hc.contDiffAt (x := w))
  have hg := (solve_smooth axisX ha).contDiffAt (x := w)
  have hz : bar axisX (bar axisY χ) w = 0 := by
    rw [bar_comm axisX axisY hc.contDiffAt,show bar axisX χ = fun _ => 0 from funext hx]
    exact bar_holomorphic _ contDiffAt_const
  have t₁ : χ w • bar axisX b w = χ w • bar axisY a w := by
    by_cases h : χ w = 0
    · rw [h,zero_smul,zero_smul]
    · rw [closed h]
  have t₂ : bar axisY χ w • bar axisX (diskPrimitive axisX a) w = bar axisY χ w • a w := by
    by_cases h : bar axisY χ w = 0
    · rw [h,zero_smul,zero_smul]
    · rw [solve_eq axisX w ha (boundary h)]
  have hsum :
      bar axisX
        ((fun p => χ p • b p) +
          (fun p => bar axisY χ p • diskPrimitive axisX a p)) w =
        bar axisX (fun p => χ p • b p) w +
          bar axisX (fun p => bar axisY χ p • diskPrimitive axisX a p) w :=
    bar_add axisX (hc.contDiffAt.smul hb.contDiffAt) (hd.smul hg)
  have hχb :
      bar axisX (fun p => χ p • b p) w =
        χ w • bar axisX b w + bar axisX χ w • b w :=
    bar_product axisX hc.contDiffAt hb.contDiffAt
  have hD :
      bar axisX (fun p => bar axisY χ p • diskPrimitive axisX a p) w =
        bar axisY χ w • bar axisX (diskPrimitive axisX a) w +
          bar axisX (bar axisY χ) w • diskPrimitive axisX a w :=
    bar_product axisX hd hg
  have hya :
      bar axisY (fun p => χ p • a p) w =
        χ w • bar axisY a w + bar axisY χ w • a w :=
    bar_product axisY hc.contDiffAt ha.contDiffAt
  unfold pairIntegrand
  calc
    bar axisX
        ((fun p => χ p • b p) +
          (fun p => bar axisY χ p • diskPrimitive axisX a p)) w =
        bar axisX (fun p => χ p • b p) w +
          bar axisX (fun p => bar axisY χ p • diskPrimitive axisX a p) w := hsum
    _ = χ w • bar axisY a w + bar axisY χ w • a w := by
      rw [hχb, hD]
      simp only [hx w, hz, zero_smul, add_zero]
      rw [t₁, t₂]
    _ = bar axisY (fun p => χ p • a p) w := hya.symm

/-- The assumptions concern only the two support strips of the fixed
cutoff and the circles used by the integral. The data may be extended
outside the chart without preserving the closedness equation there. -/
theorem pairPrimitive_grad (z : CPlane)
    (hc : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (hx : ∀ v, bar axisX χ v = 0) (h₁ : χ z = 1) (h₀ : bar axisY χ z = 0)
    (outer : ∀ t, χ (orbit axisY z 1 t) = 0 ∧ bar axisY χ (orbit axisY z 1 t) = 0)
    (closed : ∀ r t, χ (orbit axisY z r t) ≠ 0 →
        bar axisX b (orbit axisY z r t) = bar axisY a (orbit axisY z r t))
    (boundary : ∀ r t, bar axisY χ (orbit axisY z r t) ≠ 0 →
        ∀ u, a (orbit axisX (orbit axisY z r t) 1 u) = 0) :
    grad (pairPrimitive χ a b) z = (a z,b z) := by
  let g : CPlane → ℂ := fun v => χ v • a v
  have hg : ContDiff ℝ ∞ g := hc.smul ha
  have hb₁ : ∀ t, g (orbit axisY z 1 t) = 0 :=
    fun t => by simp only [g,(outer t).1,zero_smul]
  have hb₂ : ∀ t, pairIntegrand χ a b (orbit axisY z 1 t) = 0 := by
    intro t
    simp only [pairIntegrand,Pi.add_apply,(outer t).1,(outer t).2,zero_smul,add_zero]
  have h := pairIntegrand_smooth hc ha hb
  apply Prod.ext
  · change bar axisX (diskPrimitive axisY (pairIntegrand χ a b)) z = a z
    rw [solve_comm axisX axisY z h,
      diskPrimitive_congr axisY z (g := bar axisY g)
        (fun r t => bar_pairIntegrand _ hc ha hb hx (closed r t) (boundary r t)),
      ← solve_comm axisY axisY z hg,solve_eq axisY z hg hb₁]
    exact (congrArg (fun t : ℂ => t • a z) h₁).trans (one_smul _ _)
  · change bar axisY (diskPrimitive axisY (pairIntegrand χ a b)) z = b z
    rw [solve_eq axisY z h hb₂]
    simp only [pairIntegrand,Pi.add_apply,h₁,h₀,one_smul,zero_smul,add_zero]

end QHD.StacksBridge.HodgeComparison.Dolbeault
