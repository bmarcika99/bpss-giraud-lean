import QHD.Log.ConormalTransition
import QHD.Log.ChainReading

/-! Polynomial coordinates of a field in a conormal frame.
The normal sections will be recovered using the dimension of the line
bundle. No choice of a particular nonvanishing normal section is needed. -/

noncomputable section

namespace QHD.Log
open Polynomial QHD.Geometry

variable {K N V : Type*} [Field K] [AddCommGroup N] [Module K N]
    [AddCommGroup V] [Module K V] {n : N →ₗ[K] V} {l e : ℤ}

structure PolynomialField (n : N →ₗ[K] V) (l e : ℤ) where
  A : V →ₗ[K] Polynomial K
  B : V →ₗ[K] Polynomial K
  faithful : ∀ x, A x = 0 → B x = 0 → x = 0
  vertical : ∀ w, A (n w) = 0
  overlap : ∀ x, ConormalOverlap l e (A x) (B x)

namespace PolynomialField
variable (D : PolynomialField n l e)

/-- Normal and Euler readings in the frame centred at a finite mark. -/
def fibre (a : K) : V →ₗ[K] K × K :=
  ((Polynomial.leval a).comp D.B).prod
    ((Polynomial.leval a).comp (Polynomial.derivative.comp D.A))

@[simp] theorem fibre_apply (a : K) (x : V) :
    D.fibre a x = ((D.B x).eval a, (D.A x).derivative.eval a) := rfl

theorem high (x : V) (ha : D.A x = 0) (k : ℕ) (hk : l < (k : ℤ)) :
    (D.B x).coeff k = 0 := by
  have b := (D.overlap x).regularity.2.coeff_zero (k+1) (by omega)
  rw [ha,mul_zero,sub_zero,coeff_X_mul] at b
  exact b

def jets (d : ℕ) : N →ₗ[K] (Fin d → K) :=
  LinearMap.pi fun i => (lcoeff K i.val).comp (D.B.comp n)

variable [FiniteDimensional K N]

theorem jets_bijective (hn : Function.Injective n)
    (hd : (Module.finrank K N : ℤ) = max 0 (l+1)) :
    Function.Bijective (D.jets (Module.finrank K N)) := by
  have hi : Function.Injective (D.jets (Module.finrank K N)) := by
    intro w w' he
    apply hn
    rw [← sub_eq_zero,← map_sub]
    apply D.faithful _ (D.vertical _)
    have hz : D.jets (Module.finrank K N) (w-w') = 0 := by
      rw [map_sub,he,sub_self]
    apply Polynomial.ext
    intro k
    rw [coeff_zero]
    by_cases hk : k < Module.finrank K N
    · exact congrFun hz ⟨k,hk⟩
    · exact D.high _ (D.vertical _) k (by omega)
  refine ⟨hi,LinearMap.range_eq_top.mp ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [range_dim_of_injective _ hi]
  simp

/-- All polynomials of degree at most l occur, including the zero
polynomial when l is negative. -/
theorem lift_polynomial (hn : Function.Injective n)
    (hd : (Module.finrank K N : ℤ) = max 0 (l+1))
    (p : Polynomial K) (hp : ∀ k : ℕ, l < (k : ℤ) → p.coeff k = 0) :
    ∃ w, D.B (n w) = p := by
  obtain ⟨w,hw⟩ := (D.jets_bijective hn hd).2 (fun i => p.coeff i.val)
  refine ⟨w,Polynomial.ext fun k => ?_⟩
  by_cases hk : k < Module.finrank K N
  · exact congrFun hw ⟨k,hk⟩
  · have h : l < (k : ℤ) := by omega
    rw [D.high _ (D.vertical _) k h,hp k h]

theorem exists_one (hn : Function.Injective n)
    (hd : (Module.finrank K N : ℤ) = max 0 (l+1))
    (h : 0 < Module.finrank K N) : ∃ w, D.B (n w) = 1 := by
  apply D.lift_polynomial hn hd
  intro k hk
  exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; omega)

theorem kernel (hn : Function.Injective n)
    (hd : (Module.finrank K N : ℤ) = max 0 (l+1)) :
    LinearMap.range n = LinearMap.ker D.A := by
  apply le_antisymm
  · rintro _ ⟨w,rfl⟩
    exact D.vertical w
  · intro x hx
    change D.A x = 0 at hx
    obtain ⟨w,hw⟩ := D.lift_polynomial hn hd (D.B x) (D.high x hx)
    refine ⟨w,sub_eq_zero.mp (D.faithful _ ?_ ?_)⟩
    · rw [map_sub,D.vertical,hx,sub_self]
    · rw [map_sub,hw,sub_self]

end PolynomialField
end QHD.Log

#print axioms QHD.Log.PolynomialField.jets_bijective
#print axioms QHD.Log.PolynomialField.lift_polynomial
#print axioms QHD.Log.PolynomialField.exists_one
#print axioms QHD.Log.PolynomialField.kernel
