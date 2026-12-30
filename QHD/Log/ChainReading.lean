import QHD.Log.ChainCharts
import Mathlib.Algebra.AffineMonoid.UniqueSums

/-! # Recover two-point gluing by reading sections on the affine charts

On the punctured line the normal and Euler coefficients are related
by differentiation. Polynomiality in both coordinates makes both
coefficients constant. Thus a faithful reading on the first chart
gives injectivity at one endpoint. Dimension two then gives existence
for every compatible pair. -/

noncomputable section

namespace QHD.Log
open Polynomial QHD.Geometry

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every existing section has regular coordinates in the two charts.
Zero coefficients on the first chart detect the zero section. -/
def ChainReading (d : ℕ) (l r : V →ₗ[K] K × K) : Prop :=
  ∀ x : V, ∃ a b c e : Polynomial K, CompatibleFields d a b c e ∧
    l x = (a.eval 0,b.eval 0) ∧ r x = (c.eval 0,e.eval 0) ∧
    (a = 0 → b = 0 → x = 0)

variable [Infinite K]

/-- A polynomial that is also polynomial in the reciprocal variable
is constant. The extra X makes the comparison valid at zero. -/
theorem polynomial_on_both_charts {p q : Polynomial K}
    (h : ∀ z : K, z ≠ 0 → q.eval z⁻¹ = p.eval z) :
    p = C (p.eval 0) ∧ q.eval 0 = p.eval 0 := by
  have he : X * q.reverse = X * (p * X ^ q.natDegree) := by
    apply Polynomial.funext
    intro z
    by_cases hz : z = 0
    · subst z
      simp
    letI : Invertible z⁻¹ := invertibleOfNonzero (inv_ne_zero hz)
    have ht := eval₂_reverse_mul_pow (RingHom.id K) (z⁻¹) q
    rw [invOf_eq_inv,inv_inv,eval₂_id,eval₂_id,h z hz,inv_pow,← div_eq_mul_inv] at ht
    have hh := (div_eq_iff (pow_ne_zero _ hz)).mp ht
    simp only [eval_mul,eval_X,eval_pow,hh]
  have hr : q.reverse = p * X ^ q.natDegree := mul_left_cancel₀ X_ne_zero he
  have hd : q.natDegree = 0 := by
    by_contra hn
    have hc : q.reverse.coeff 0 = (p * X ^ q.natDegree).coeff 0 :=
      congrArg (fun f : Polynomial K => f.coeff 0) hr
    rw [coeff_zero_reverse,coeff_mul_X_pow',if_neg (by omega)] at hc
    have hq : q ≠ 0 := fun hq => hn (by rw [hq,natDegree_zero])
    exact leadingCoeff_ne_zero.mpr hq hc
  have hq : q = C (q.coeff 0) := by
    apply Polynomial.ext
    intro n
    by_cases hn : n = 0
    · subst n
      simp
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_C]
    simp [hn,Ne.symm hn]
  rw [hd,pow_zero,mul_one] at hr
  have hp : p = C (q.coeff 0) := hr.symm.trans
    ((congrArg (fun f : Polynomial K => f.reverse) hq).trans (reverse_C _))
  have ev : q.eval 0 = q.coeff 0 := by
    simpa only [eval_C] using congrArg (fun f : Polynomial K => f.eval 0) hq
  rw [hp,ev,eval_C]
  exact ⟨rfl,rfl⟩

theorem CompatibleFields.constants {d : ℕ} {a b c e : Polynomial K}
    (h : CompatibleFields d a b c e) :
    a = C (a.eval 0) ∧ b = C (b.eval 0) ∧
    (c.eval 0,e.eval 0) = (a.eval 0 + (d : K) * b.eval 0,-b.eval 0) := by
  have ht : ∀ z : K, z ≠ 0 → (-e).eval z⁻¹ = b.eval z := by
    intro z hz
    have he := (h z hz).2
    rw [← mul_assoc,mul_inv_cancel₀ hz,one_mul,mul_comm z (b.eval z),
      mul_assoc,mul_inv_cancel₀ hz,mul_one] at he
    rw [eval_neg]
    linear_combination -he
  have hn : ∀ z : K, z ≠ 0 → c.eval z⁻¹ = (a + C (d : K) * b).eval z := by
    intro z hz
    rw [eval_add,eval_mul,eval_C]
    apply mul_right_cancel₀ (pow_ne_zero d hz)
    linear_combination (h z hz).1 + (b.eval z) * euler_monomial d z
  obtain ⟨hb,he⟩ := polynomial_on_both_charts ht
  obtain ⟨ha,hc⟩ := polynomial_on_both_charts hn
  rw [eval_neg] at he
  rw [eval_add,eval_mul,eval_C] at hc
  rw [eval_add,eval_mul,eval_C,map_add,map_mul] at ha
  have ha' : a = C (a.eval 0) := by
    exact add_right_cancel (ha.trans
      (congrArg (fun f : Polynomial K => C (a.eval 0) + C (d : K) * f) hb.symm))
  exact ⟨ha',hb,Prod.ext hc (by change e.eval 0 = -b.eval 0; linear_combination -he)⟩

theorem ChainReading.endpoints {d : ℕ} {l r : V →ₗ[K] K × K} (h : ChainReading d l r) :
    Function.Injective l ∧ ∀ x, r x = ((l x).1 + (d : K) * (l x).2,-(l x).2) := by
  constructor
  · intro x y he
    obtain ⟨a,b,c,e,hc,hl,_,hz⟩ := h (x-y)
    rw [map_sub,he,sub_self] at hl
    have ha : a.eval 0 = 0 := congrArg Prod.fst hl.symm
    have hb : b.eval 0 = 0 := congrArg Prod.snd hl.symm
    obtain ⟨fa,fb,_⟩ := hc.constants
    exact sub_eq_zero.mp (hz (fa.trans (by rw [ha,map_zero])) (fb.trans (by rw [hb,map_zero])))
  · intro x
    obtain ⟨a,b,c,e,hc,hl,hr,_⟩ := h x
    rw [hl,hr]
    exact hc.constants.2.2

theorem ChainReading.glue {d : ℕ} {l r : V →ₗ[K] K × K}
    (h : ChainReading d l r) [FiniteDimensional K V] (hd : Module.finrank K V = 2) :
    ChainGlue d l r := by
  obtain ⟨hi,hr⟩ := h.endpoints
  have hs : Function.Surjective l := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [range_dim_of_injective l hi,hd]
    simp [Module.finrank_prod]
  intro a b c e hc
  obtain ⟨x,hx⟩ := hs (a.eval 0,b.eval 0)
  refine ⟨x,hx,?_⟩
  rw [hr,hx]
  exact hc.constants.2.2.symm

end QHD.Log

#print axioms QHD.Log.polynomial_on_both_charts
#print axioms QHD.Log.CompatibleFields.constants
#print axioms QHD.Log.ChainReading.endpoints
#print axioms QHD.Log.ChainReading.glue
