import QHD.StacksBridge.ABCGoodCharacteristic

/-! # The BPSS inequality on the exceptional divisor

The logarithmic sheaf in the statement is the intersection of the
geometric normal kernels. The two affine charts and their equations
occur only in the proof. The same calculation gives the exact correction
from logarithmic to ordinary tangent cohomology.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v w

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Lattice OpenCech LogTangent

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 560000

attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)} {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

variable [CharZero K] [Algebra K A] [IsLocalRing A]
    {C : ι → EmbeddedLine (algebraMap K A) f}

variable [Algebra.EssFiniteType K A]

/-- The intrinsic logarithmic estimate for a full ABC exceptional divisor.
The resolution supplies the affine charts, canonical power and line frames. -/
theorem abc_logarithmic_cohomology
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical) :
    let S := logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)
    let T := tangentSheaf (resolutionOver (algebraMap K A) f)
    FiniteDimensional K (fieldH (algebraMap K A) f 1 S) ∧
    FiniteDimensional K (fieldH (algebraMap K A) f 1 T) ∧
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim (algebraMap K A) f 1 T : ℤ) =
        hDim (algebraMap K A) f 1 S + ∑ i, (-M.entry i i - 1) := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  have rational := (resolution_rational_iff_cartier (H.family proj iso) H.configuration).mp rat
  exact abc_logarithmic_cohomology_goodCharacteristic
    (M.goodCharacteristic_of_charZero K) b a proj iso H nodes rational

/-- The BPSS inequality with rationality stated as vanishing of H¹ of
the structure sheaf. No numerical rationality certificate is required. -/
theorem abc_logarithmic_bound
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    (hDim (algebraMap K A) f 1
      (logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)) : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  abc_logarithmic_bound_of_charZero_via_goodCharacteristic b a proj iso H nodes rational

end QHD.StacksBridge
