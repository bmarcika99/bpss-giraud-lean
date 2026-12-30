import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic

/-! Arithmetic of Section 4 of BPSS-Giraud-v16.
Use twice the quadratic function: q2 = 2 q, so no division of integers
or characteristic-vector/parity lemma is needed for these estimates. -/

namespace QHD.Lattice

/-- The diagonal and linear vertex contribution, excluding valency. -/
def vertexTerm (d x : ℤ) : ℤ := -d * x^2 + (d - 6) * x

/-- The off-diagonal and valency contributions of a single undirected edge. -/
def edgeTerm (x y : ℤ) : ℤ := 2*x*y + 2*x + 2*y

theorem edgeTerm_symm (x y : ℤ) : edgeTerm x y = edgeTerm y x := by
  unfold edgeTerm
  ring

theorem consecutive_nonneg (u : ℤ) : 0 ≤ u * (u + 1) := by
  by_cases hu : 0 ≤ u
  · exact mul_nonneg hu (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem b1_increment_le (u : ℤ) : -u * (u + 3) ≤ 2 := by
  have h := consecutive_nonneg (u + 1)
  nlinarith only [h]

theorem b2_increment_le (u : ℤ) : -u * (u + 1) ≤ 0 := by
  have h := consecutive_nonneg u
  nlinarith only [h]

theorem modification_increment_le (k a : ℤ) (hk : 1 ≤ k) :
    -(k-1) * a * (a-1) ≤ 0 := by
  have ha : 0 ≤ a * (a-1) := by
    have h := consecutive_nonneg (a-1)
    nlinarith only [h]
  have h := mul_nonneg (show 0 ≤ k-1 by omega) ha
  nlinarith only [h]

theorem b1_local_identity (d x z : ℤ) :
    vertexTerm (d+1) x + vertexTerm 1 z + edgeTerm x z - vertexTerm d x =
      -(z-x)*(z-x+3) := by
  unfold vertexTerm edgeTerm
  ring

theorem b2_local_identity (d e x y z : ℤ) :
    vertexTerm (d+1) x + vertexTerm (e+1) y + vertexTerm 1 z +
      edgeTerm x z + edgeTerm z y -
      (vertexTerm d x + vertexTerm e y + edgeTerm x y) =
      -(z-x-y)*(z-x-y+1) := by
  unfold vertexTerm edgeTerm
  ring

theorem modification_local_identity (k a : ℤ) :
    vertexTerm k a - vertexTerm 1 a = -(k-1)*a*(a-1) := by
  unfold vertexTerm
  ring

inductive Kind where
  | A | B | C
  deriving DecidableEq, Repr

def Kind.finalWeight : Kind → ℤ
  | .A => 4
  | .B => 3
  | .C => 2

theorem Kind.finalWeight_ge (k : Kind) : 1 ≤ k.finalWeight := by
  cases k <;> norm_num [Kind.finalWeight]

/-- Explicit q2 of the initial star. Variables are the central coefficient
and the three leaf coefficients, respectively. -/
def initialPolynomial (k : Kind) (a b c d : ℤ) : ℤ :=
  match k with
  | .A => -a^2 - 3*b^2 - 3*c^2 - 3*d^2 + 2*a*(b+c+d) + a-b-c-d
  | .B => -a^2 - 4*b^2 - 4*c^2 - 2*d^2 + 2*a*(b+c+d) + a-2*d
  | .C => -a^2 - 6*b^2 - 3*c^2 - 2*d^2 + 2*a*(b+c+d) + a+2*b-c-2*d

theorem initial_A_square (a b c d : ℤ) :
    12 * initialPolynomial .A a b c d =
      3 - (2*a-1-6*b)^2 - (2*a-1-6*c)^2 - (2*a-1-6*d)^2 := by
  unfold initialPolynomial
  ring

theorem initial_B_square (a b c d : ℤ) :
    4 * initialPolynomial .B a b c d =
      2 - (a-4*b)^2 - (a-4*c)^2 - 2*(a-2*d-1)^2 := by
  unfold initialPolynomial
  ring

theorem initial_C_square (a b c d : ℤ) :
    12 * initialPolynomial .C a b c d =
      9 - 2*(a-6*b+1)^2 - (2*a-6*c-1)^2 - 6*(a-2*d-1)^2 := by
  unfold initialPolynomial
  ring

theorem initialPolynomial_le (k : Kind) (a b c d : ℤ) :
    initialPolynomial k a b c d ≤ 0 := by
  cases k with
  | A =>
    have h : 12 * initialPolynomial .A a b c d ≤ 3 := by
      rw [initial_A_square]
      nlinarith only [sq_nonneg (2*a-1-6*b), sq_nonneg (2*a-1-6*c),
        sq_nonneg (2*a-1-6*d)]
    omega
  | B =>
    have h : 4 * initialPolynomial .B a b c d ≤ 2 := by
      rw [initial_B_square]
      nlinarith only [sq_nonneg (a-4*b), sq_nonneg (a-4*c),
        sq_nonneg (a-2*d-1)]
    omega
  | C =>
    have h : 12 * initialPolynomial .C a b c d ≤ 9 := by
      rw [initial_C_square]
      nlinarith only [sq_nonneg (a-6*b+1), sq_nonneg (2*a-6*c-1),
        sq_nonneg (a-2*d-1)]
    omega

#print axioms initialPolynomial_le
#print axioms b1_local_identity
#print axioms b2_local_identity
#print axioms modification_local_identity

end QHD.Lattice
