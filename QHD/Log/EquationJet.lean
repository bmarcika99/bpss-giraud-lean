import QHD.Log.PolynomialFields

/-! The first jet of a field acting on a local equation. On the other
component the equation has a simple zero. On its own conormal line the
same equation is a unit times the chosen generator. -/

noncomputable section

namespace QHD.Log
open Polynomial
variable {K : Type*} [Field K]

/-- Equality of operators modulo the square of the maximal ideal.
The polynomial Q represents the quotient of the derivative by the
equation. Its constant term in the centred coordinate is b. -/
def EquationJet (a c b : K) (A B p : Polynomial K) : Prop :=
  ∃ Q R : Polynomial K, Q.eval a = b ∧
    C c * (A * p.derivative + B * p) = Q * p + ((X - C a) * (X - C a)) * R

namespace EquationJet
variable {a c b : K} {A B p : Polynomial K}

theorem parameter (h : EquationJet a c b A 0 p) (hc : c ≠ 0)
    (hp : p.eval a = 0) (hd : p.derivative.eval a ≠ 0) :
    A.eval a = 0 ∧ c * A.derivative.eval a = b := by
  obtain ⟨Q,R,hQ,e⟩ := h
  have he := congrArg (fun f : Polynomial K => f.eval a) e
  have ha : A.eval a = 0 := by
    simpa [hp,hc,hd] using he
  refine ⟨ha,?_⟩
  have he' := congrArg (fun f : Polynomial K => f.derivative.eval a) e
  apply mul_right_cancel₀ hd
  simpa [derivative_mul,hp,ha,hQ,mul_assoc] using he'

theorem conormal (h : EquationJet a c b A B p) (hp : p.eval a ≠ 0) (ha : A.eval a = 0) :
    c * B.eval a = b := by
  obtain ⟨Q,R,hQ,e⟩ := h
  apply mul_right_cancel₀ hp
  simpa [ha,hQ,mul_assoc] using congrArg (fun f : Polynomial K => f.eval a) e

end EquationJet
end QHD.Log

#print axioms QHD.Log.EquationJet.parameter
#print axioms QHD.Log.EquationJet.conormal
