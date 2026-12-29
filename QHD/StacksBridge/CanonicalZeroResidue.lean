import QHD.StacksBridge.CanonicalGiraudPositivity
import QHD.Numerical.ResolutionWeights
import QHD.Numerical.LowPeeling

/-!
# The explicit zero-residue cycle comparison on the canonical ABC geometry

The numerical cycle is `beforeZeros`; the integral endpoint is
`maxFloorInner`.  Their difference is exactly `zeroBlock`, whose support
is the zero-residue locus of the shifted logarithmic Chern class.  The
forest normalization already constructed in `CanonicalGeometry` gives the
required section comparison on this block.  We also identify every shifted
residue in the ordered computation with the residue of the same global EV
connection in its exceptional frame.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w'

namespace QHD.StacksBridge

open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Log QHD.Lattice
open QHD.StacksBridge.OpenCech

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {O S L : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {H : Type w'} [Field H] [Algebra K H]
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

namespace CanonicalGeometry

variable (G : CanonicalGeometry ρ f E M O S L H)

/-- The numerical zero-phase cycle `E' + cutoff(b)`, where
`b = logClass(z) - E'`. -/
def numericalZeroCycle : ICycle ι := beforeZeros M G.z

/-- The integral zero-phase endpoint `max(E', floor(z))`. -/
def integralZeroCycle : ICycle ι := M.maxFloorInner G.z

/-- The correction from the numerical cycle to the integral endpoint.
Its positive coefficients are exactly the zero-residue components. -/
def zeroResidueBlock : ICycle ι := zeroBlock M G.z

theorem numericalZeroCycle_eq_inner_add_cutoff :
    G.numericalZeroCycle =
      M.innerCycle + cutoff (shifted M G.z) := rfl

theorem integralZeroCycle_eq_floor_max :
    G.integralZeroCycle =
      fun i => max (M.innerCycle i) (Int.floor (G.z i)) := rfl

theorem integralZeroCycle_eq_inner_add_afterZero :
    G.integralZeroCycle = M.innerCycle + afterZero (shifted M G.z) := by
  change (fun i => max (M.innerCycle i) (Int.floor (G.z i))) =
    M.innerCycle + afterZero
      (G.z - (fun _ => (1 : ℚ)) - castCycle M.innerCycle)
  exact (zero_divisor_max_formula G.z M.innerCycle).symm

/-- Exact numerical-versus-integral comparison: the integral endpoint is
obtained by adding precisely the zero-residue block. -/
theorem integral_eq_numerical_add_zeroResidueBlock :
    G.integralZeroCycle = G.numericalZeroCycle + G.zeroResidueBlock := by
  change M.maxFloorInner G.z = beforeZeros M G.z + zeroBlock M G.z
  exact (end_of_zeros M G.z).symm

theorem numericalZeroCycle_le_integralZeroCycle :
    G.numericalZeroCycle ≤ G.integralZeroCycle := by
  intro i
  rw [G.integral_eq_numerical_add_zeroResidueBlock]
  exact le_add_of_nonneg_right (zeroBlock_nonneg M G.z i)

/-- The support of the correction is exactly the zero-residue locus at
the numerical cutoff. -/
theorem zeroResidueBlock_support_iff (i : ι) :
    0 < G.zeroResidueBlock i ↔
      residue (shifted M G.z) (cutoff (shifted M G.z)) i = 0 := by
  change 0 < zeroBlock M G.z i ↔ _
  rw [in_zero_iff, zeroDifference_eq]

/-- The rational scalar used by `RationalPair.Pairs.images` is the
residue of the same global EV connection: this is the branch-frame weight
of the connection constructed from `G.coordinates` and `G.atlas`. -/
theorem nonzeroImageScalar_is_EV (D : ICycle ι) (i : ι) :
    algebraMap K H (algebraMap ℚ K (residue (logClass G.z) D i)) =
      (G.atlas.branch i).toFrame.weight (D i) := by
  simpa [logChernCycle, residue] using (G.branch_residue D i).symm

theorem shifted_branch_connection_weight (D : ICycle ι) (i : ι) :
    (G.atlas.branch i).toFrame.weight (M.innerCycle i + D i) =
      algebraMap K H (algebraMap ℚ K
        (residue (shifted M G.z) D i)) := by
  change (G.atlas.branch i).toFrame.weight ((M.innerCycle + D) i) = _
  rw [G.branch_residue (M.innerCycle + D) i]
  apply congrArg (fun q : ℚ => algebraMap K H (algebraMap ℚ K q))
  change ((M.innerCycle i + D i : ℤ) : ℚ) - G.logChernCycle i =
    (D i : ℚ) - (G.logChernCycle i - (M.innerCycle i : ℚ))
  push_cast
  ring

theorem zeroResidueBlock_connection_weight (i : ι) :
    (G.atlas.branch i).toFrame.weight
        (M.innerCycle i + cutoff (shifted M G.z) i) =
      algebraMap K H (algebraMap ℚ K
        (residue (shifted M G.z) (cutoff (shifted M G.z)) i)) := by
  simpa [logChernCycle, shifted] using
    G.shifted_branch_connection_weight (cutoff (shifted M G.z)) i

/-- Every zero-residue computation step is a zero residue of the actual
global EV connection in the corresponding exceptional twist frame. -/
theorem zeroResidueBlock_connection_zero (i : ι)
    (h : 0 < G.zeroResidueBlock i) :
    (G.atlas.branch i).toFrame.weight
        (M.innerCycle i + cutoff (shifted M G.z) i) = 0 := by
  rw [G.zeroResidueBlock_connection_weight]
  have hz := (G.zeroResidueBlock_support_iff i).mp h
  simp [hz]

theorem zeroStep_connection_weight (D : ICycle ι) (i : ι)
    (h : M.ZeroStep (shifted M G.z) D i) :
    (G.atlas.branch i).toFrame.weight (M.innerCycle i + D i) = 0 := by
  rcases h with ⟨_, hz⟩
  rw [G.shifted_branch_connection_weight D i, hz]
  simp

/-- The zero-phase part of the ordered Giraud computation, starting at the
numerical cycle and ending at the integral zero-phase endpoint.  Its
nonintegrality and rationality hypotheses are discharged from the actual
canonical geometry. -/
theorem giraudZeroPhasePath
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    UnitPath (M.ZeroStep (G.logChernCycle - castCycle M.innerCycle))
      (cutoff (G.logChernCycle - castCycle M.innerCycle))
      (afterZero (G.logChernCycle - castCycle M.innerCycle)) := by
  have hc : M.CutConnected := M.cutConnected_of_connected G.connected
  have hp := G.anticanonical_positive b R
  have hnz := G.anticanonical_ne_zero b R
  have hr := G.rationalNumerical r
  have hnode : ∃ i, 3 ≤ M.valency i := by
    obtain ⟨i, _, _, hi, _⟩ := G.nodes
    exact ⟨i, hi⟩
  obtain ⟨_, hzero, _⟩ :=
    M.log_ordered_sequence (z := G.z) (w := G.giraudCycle)
      hc G.adjunction hp hnz hr hnode G.giraudCycle_isLeastFeasible
  simpa [logChernCycle] using hzero

/-- Construct the zero-residue coordinates directly from the actual
canonical field charts and their marked exceptional branches. -/
def zeroResidueCoordinates
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M) :
    ZeroCoordinates M G.z K (zeroSections ρ f E M G.z S) :=
  G.marked.coordinates G.adjunction R.simple
    (M.cutConnected_of_connected G.connected) G.nodes

/-- The actual forest normalization on the zero-residue block.  This is
constructed from `G.marked`, the two-open rational pair, acyclicity and
edge-disjointness; no normalization data are supplied as hypotheses. -/
def zeroResidueNormalization
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M) :
    ZeroNormalization ρ f G.normal M G.z (G.zeroResidueCoordinates R) :=
  G.cover.forestNormalization G.marked G.adjunction R.simple
    (M.cutConnected_of_connected G.connected) G.nodes
    (M.leafPeelable_of_support_acyclic G.acyclic) G.disjoint

theorem zeroResidueTangentVanish
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1) :
    ∀ x i, (G.zeroResidueCoordinates R).tangent x i = 0 := by
  exact (G.zeroResidueCoordinates R).vanish simple
    (M.leafPeelable_of_support_acyclic G.acyclic)

/-- The explicit zero-block dimension comparison obtained from the
constructed forest normalization.  This is the conormal inequality used
by the strict logarithmic comparison theorem. -/
theorem zeroResidueBlockComparison
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1) :
    (dimensions ρ f E S).q0 G.numericalZeroCycle G.zeroResidueBlock ≤
      (dimensions ρ f E O).q0 G.numericalZeroCycle G.zeroResidueBlock := by
  have a := layers_finite_of_components ρ f E O
    (components_finite_of_p1 ρ f E G.trivialLine)
  have b := layers_finite_of_components ρ f E S G.finiteS
  have hB := beforeZeros_nonneg M G.z
  have hD := zeroBlock_nonneg M G.z
  letI hO := (block_finite ρ f E O a hB hD).1
  letI hS := (block_finite ρ f E S b hB hD).1
  exact (G.zeroResidueNormalization R).bound simple
    (M.leafPeelable_of_support_acyclic G.acyclic)

end CanonicalGeometry
end QHD.StacksBridge

end
