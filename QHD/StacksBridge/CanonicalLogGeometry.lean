import QHD.StacksBridge.CanonicalZeroResidue

/-!
# Canonical assembly of the v16 Giraud obstruction

The canonical proof already has the correct H⁰ normal inclusion: it is
`RationalPair.NormalH0.map`, constructed on the two-open cover and used by
`CanonicalGeometry.images`.  It is not definitionally the map induced by
the sheaf morphism `ComponentSequences.normal`.

Consequently, the generic `LogGeometry.ResidueSquares` adapter is
unnecessarily strong for this construction: it asks for the latter map.
We do not identify those maps without a separate geometric naturality
proof.  Instead, this module exposes the three already-proved canonical
residue cases and invokes `CanonicalGeometry.bound` directly.  This is the
existing canonical endpoint of the manuscript's Giraud argument.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w'

namespace QHD.StacksBridge

open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Deformation QHD.Lattice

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

include G

/-- The nonzero-residue comparison used by the canonical Giraud bound.
This is the actual two-open `NormalH0` construction, not a separately
postulated component normal map. -/
theorem nonzero_residue_comparison (z : RCycle ι)
    (hz : M.IsAnticanonical z) :
    CycleDimensions.NonzeroImages M z
      (dimensions ρ f E S) (dimensions ρ f E O) :=
  G.images z hz

/-- The scalar in the nonzero-residue comparison is the exceptional-frame
weight of the global EV connection constructed from `G.coordinates` and
`G.atlas`. -/
theorem nonzero_residue_scalar_is_EV (D : ICycle ι) (i : ι) :
    algebraMap K H (algebraMap ℚ K (residue (logClass G.z) D i)) =
      (G.atlas.branch i).toFrame.weight (D i) :=
  G.nonzeroImageScalar_is_EV D i

/-- The explicit numerical/integral zero-residue comparison, obtained from
the constructed forest normalization. -/
theorem zero_residue_comparison
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1) :
    (dimensions ρ f E S).q0 G.numericalZeroCycle G.zeroResidueBlock ≤
      (dimensions ρ f E O).q0 G.numericalZeroCycle G.zeroResidueBlock :=
  G.zeroResidueBlockComparison R simple

/-- The explicit zero-block comparison is exactly the conormal inequality
already consumed by `CanonicalGeometry.bound`, after unfolding the names
of its numerical and integral zero-phase cycles. -/
theorem conormal_is_zero_residue_comparison
    {k : Kind} {g : QHD.Lattice.Graph}
    (R : MatrixRealization g k.finalWeight M)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1) :
    (dimensions ρ f E S).q0 G.numericalZeroCycle G.zeroResidueBlock ≤
      (dimensions ρ f E O).q0 G.numericalZeroCycle G.zeroResidueBlock := by
  simpa [numericalZeroCycle, zeroResidueBlock] using
    G.conormal R simple G.z G.adjunction

/-- The distinguished positive-residue terminal comparison for the actual
Giraud cycle `Z_L`. -/
theorem distinguished_terminal_comparison
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (dimensions ρ f E S).h G.giraudCycle ≤
      (dimensions ρ f E L).h G.giraudCycle +
        (dimensions ρ f E O).h G.giraudCycle :=
  G.giraud_terminal_bound r b R

/-- The complete v16 logarithmic cohomology estimate, with the nonzero,
zero and terminal residue cases supplied by the existing canonical
constructions.  This deliberately invokes the canonical endpoint rather
than coercing `NormalH0.map` to a different sheaf-induced map. -/
theorem logarithmic_bound_from_canonical_geometry
    [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 :=
  G.bound r b R

end CanonicalGeometry
end QHD.StacksBridge

#print axioms QHD.StacksBridge.CanonicalGeometry.nonzero_residue_comparison
#print axioms QHD.StacksBridge.CanonicalGeometry.nonzero_residue_scalar_is_EV
#print axioms QHD.StacksBridge.CanonicalGeometry.zero_residue_comparison
#print axioms QHD.StacksBridge.CanonicalGeometry.conormal_is_zero_residue_comparison
#print axioms QHD.StacksBridge.CanonicalGeometry.distinguished_terminal_comparison
#print axioms QHD.StacksBridge.CanonicalGeometry.logarithmic_bound_from_canonical_geometry
