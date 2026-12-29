import QHD.Lattice.MatrixBridge
import QHD.Numerical.Peeling

/-! Numerical Riemann--Roch on finite exceptional cycles. The factor of
2 avoids division in the exceptional lattice. The increment is proved
from the matrix, not postulated. The geometric comparison of Euler
characteristics is proved in CycleCohomology from restriction data. -/

namespace QHD.Numerical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bump_eq_add_basis (D : ICycle ι) (i : ι) :
    bump D i = D + basisCycle i := by
  funext j
  rfl

theorem bump_sub_basis (D : ICycle ι) (i : ι) :
    bump (D - basisCycle i) i = D := by
  rw [bump_eq_add_basis]
  abel

namespace Intersection

/-- Integral intersection pairing. -/
def pairing (M : Intersection ι) (D C : ICycle ι) : ℤ :=
  ∑ i, D i * M.irow C i

theorem pairing_symm (M : Intersection ι) (D C : ICycle ι) :
    M.pairing D C = M.pairing C D := by
  unfold pairing irow
  simp only [Finset.mul_sum]
  calc
    (∑ i, ∑ j, D i * (M.entry i j * C j)) =
        ∑ j, ∑ i, D i * (M.entry i j * C j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [M.symm j i]
      ring

theorem pairing_add_left (M : Intersection ι) (D C F : ICycle ι) :
    M.pairing (D+C) F = M.pairing D F + M.pairing C F := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

theorem pairing_add_right (M : Intersection ι) (D C F : ICycle ι) :
    M.pairing D (C+F) = M.pairing D C + M.pairing D F := by
  rw [M.pairing_symm D (C+F), M.pairing_add_left,
    M.pairing_symm C D, M.pairing_symm F D]

@[simp] theorem pairing_basis_left (M : Intersection ι) (i : ι) (D : ICycle ι) :
    M.pairing (basisCycle i) D = M.irow D i := by
  classical
  simp [pairing, basisCycle, ite_mul]

@[simp] theorem irow_basis_self (M : Intersection ι) (i : ι) :
    M.irow (basisCycle i) i = M.entry i i := by
  classical
  simp [irow, basisCycle, mul_ite]

def degreeSum (D deg : ICycle ι) : ℤ := ∑ i, D i * deg i

theorem degreeSum_add_basis (D deg : ICycle ι) (i : ι) :
    degreeSum (D + basisCycle i) deg = degreeSum D deg + deg i := by
  classical
  simp [degreeSum, basisCycle, add_mul, Finset.sum_add_distrib, ite_mul]

theorem canonicalExpression_eq (M : Intersection ι) (D : ICycle ι) :
    M.canonicalExpression D = M.pairing D D - degreeSum D (fun i => 2 + M.entry i i) := by
  simp [canonicalExpression, pairing, degreeSum, mul_sub, Finset.sum_sub_distrib]

/-- The arithmetic-genus increment of a single rational component. -/
theorem canonicalExpression_bump (M : Intersection ι) (D : ICycle ι) (i : ι) :
    M.canonicalExpression (bump D i) = M.canonicalExpression D + 2*M.irow D i - 2 := by
  rw [bump_eq_add_basis, M.canonicalExpression_eq, M.canonicalExpression_eq D,
    degreeSum_add_basis, M.pairing_add_left,
    M.pairing_add_right D D (basisCycle i),
    M.pairing_add_right (basisCycle i) D (basisCycle i),
    M.pairing_symm D (basisCycle i)]
  simp only [M.pairing_basis_left, M.irow_basis_self]
  ring

/-- Twice chi(D,P|D), expressed solely through the matrix and multidegrees. -/
def eulerTwice (M : Intersection ι) (deg D : ICycle ι) : ℤ :=
  - M.canonicalExpression D + 2 * degreeSum D deg

@[simp] theorem eulerTwice_zero (M : Intersection ι) (deg : ICycle ι) :
    M.eulerTwice deg 0 = 0 := by
  simp [eulerTwice, canonicalExpression, degreeSum]

/-- The quotient on E_i has degree deg_i - D E_i. -/
theorem eulerTwice_bump (M : Intersection ι) (deg D : ICycle ι) (i : ι) :
    M.eulerTwice deg (bump D i) = M.eulerTwice deg D + 2*(deg i - M.irow D i + 1) := by
  unfold eulerTwice
  rw [M.canonicalExpression_bump, bump_eq_add_basis, degreeSum_add_basis]
  ring

/-- Euler characteristic and the logarithmic Giraud function have opposite
signs for the multidegree 2-valency of L. -/
theorem eulerTwice_log_degree (M : Intersection ι) (D : ICycle ι) :
    M.eulerTwice (fun i => 2 - M.valency i) D = -M.logQuadraticTwice D := by
  have he : M.canonicalExpression D - 2*degreeSum D (fun i => 2 - M.valency i) =
      M.logQuadraticTwice D := by
    unfold canonicalExpression degreeSum logQuadraticTwice
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  unfold eulerTwice
  omega

end Intersection
end QHD.Numerical

#print axioms QHD.Numerical.Intersection.canonicalExpression_bump
#print axioms QHD.Numerical.Intersection.eulerTwice_bump
#print axioms QHD.Numerical.Intersection.eulerTwice_log_degree
