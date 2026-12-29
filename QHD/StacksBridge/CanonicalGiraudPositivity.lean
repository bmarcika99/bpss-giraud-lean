import QHD.StacksBridge.CanonicalGiraudTwist

/-! # Strict positivity of the distinguished Giraud residues

The numerical rationality inequality is recovered from the actual
`H^1(O_X)=0` field in `CanonicalGeometry`, using the existing cycle
cohomology dimensions and the component restrictions of the structure
sheaf.  Nonintegrality of the anticanonical cycle then forces the Giraud
Lipman cycle to be nonzero.  Connectedness and negative definiteness
upgrade its already established anti-nef property to strict positivity.

The resulting positive residues are fed directly into the existing
terminal thickening and terminal-dimension constructions.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w'

namespace QHD.StacksBridge

open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Lattice
open QHD.StacksBridge.OpenCech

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

section Rationality

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

include G

/-- Recover numerical rationality from the actual vanishing field
`G.rational`.  The structure-sheaf component restrictions give the
line data, `G.units` gives a nonzero section on every effective cycle,
and properness supplies the cycle-dimension identities. -/
theorem rationalNumerical (r : ExceptionalFamily f E) : M.RationalNumerical := by
  let hf : LayersFinite ρ f E O :=
    layers_finite_of_components ρ f E O
      (components_finite_of_p1 ρ f E G.trivialLine)
  have v : (dimensions ρ f E O).Valid :=
    dimensions_valid ρ f E O r hf
  have l : (dimensions ρ f E O).Line M 0 :=
    dimensions_line ρ f E r G.trivialLine
  have h0 : (dimensions ρ f E O).h 0 = 0 := by
    rw [dimensions_origin]
    letI : Subsingleton (fieldH ρ f 1 O) := G.rational
    letI : Finite (fieldH ρ f 1 O) := Finite.of_subsingleton
    unfold hDim
    rw [Module.finrank_zero_iff.mpr G.rational, Int.ofNat_zero]
  exact CycleDimensions.rational v l h0 G.units

end Rationality

section PositiveResidues

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- The anticanonical rational cycle is nonzero; the two-node hypothesis
provides a component, and the ABC diagonal bounds make every coefficient
strictly positive. -/
theorem anticanonical_ne_zero
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    G.z ≠ 0 := by
  obtain ⟨i, _, _, _, _⟩ := G.nodes
  have hp := G.anticanonical_positive b R i
  intro hz
  have hzero : G.z i = 0 := congrFun hz i
  rw [hzero] at hp
  exact (lt_irrefl (0 : ℚ)) hp

/-- The rational logarithmic Chern class is not integral.  Otherwise its
integral translate by the reduced exceptional cycle would make the
anticanonical cycle integral, contradicting numerical rationality. -/
theorem logChernCycle_nonintegral (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    ¬ ∃ D : ICycle ι, castCycle D = G.logChernCycle := by
  have hr : M.RationalNumerical := G.rationalNumerical r
  have hp : ∀ i, 0 ≤ G.z i := fun i => (G.anticanonical_positive b R i).le
  have hnz : G.z ≠ 0 := G.anticanonical_ne_zero b R
  have hni := M.anticanonical_nonintegral G.adjunction hr hp hnz
  intro h
  obtain ⟨D, hD⟩ := h
  exact hni ⟨D + reducedCycle, by
    rw [castCycle_add, hD]
    funext i
    simp [logChernCycle, logClass, reducedCycle]⟩

/-- The negative Chern class of `L(-Z_L)` cannot vanish: vanishing would
make the rational logarithmic Chern class integral. -/
theorem giraudLipmanCycle_ne_zero (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    G.giraudLipmanCycle ≠ 0 := by
  intro h
  exact G.logChernCycle_nonintegral r b R ⟨G.giraudCycle, by
    funext i
    have hi := congrFun h i
    change (G.giraudCycle i : ℚ) - G.logChernCycle i = 0 at hi
    exact sub_eq_zero.mp hi⟩

/-- Strict positivity of the rational Lipman cycle of the distinguished
Giraud twist.  This is the connected negative-definite cone principle
applied to the anti-nef cycle already constructed in
`CanonicalGiraudTwist`. -/
theorem giraudLipmanCycle_positive (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    ∀ i, 0 < G.giraudLipmanCycle i := by
  exact M.cone_strict (M.cutConnected_of_connected G.connected)
    G.giraudLipmanCycle G.giraudLipmanCycle_antinef
    (G.giraudLipmanCycle_ne_zero r b R)

/-- The actual component residue of the connection on `L(-Z_L)` is
strictly positive.  This is the rational residue before embedding it into
the function field, where no order is assumed. -/
theorem giraudResidue_positive (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    ∀ i, 0 < residue (logClass G.z) G.giraudCycle i := by
  intro i
  change 0 < G.giraudLipmanCycle i
  exact G.giraudLipmanCycle_positive r b R i

/-- The positive distinguished residues instantiate the existing
terminal normal-chart filtration for every effective thickening cycle. -/
theorem giraudTerminalCharts (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    {D : ICycle ι} (hD : 0 ≤ D) :
    HasNormalCharts (residue (logClass G.z) G.giraudCycle)
      (fieldH ρ f 1 (onCycle E L G.giraudCycle D))
      (fieldH ρ f 1 (onCycle E S G.giraudCycle D))
      (fieldH ρ f 1 (onCycle E O G.giraudCycle D)) := by
  exact G.thickening r (G.giraudCycle_effective b R)
    (G.giraudResidue_positive r b R) hD

/-- Terminal dimension comparison specialized to the actual Giraud
cycle.  It uses the existing finite-thickening filtration rather than an
additional positivity or vanishing hypothesis. -/
theorem giraud_terminal_bound (r : ExceptionalFamily f E)
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (dimensions ρ f E S).h G.giraudCycle ≤
      (dimensions ρ f E L).h G.giraudCycle +
        (dimensions ρ f E O).h G.giraudCycle := by
  exact G.terminal_bound r G.z G.giraudCycle G.adjunction
    (G.giraudResidue_positive r b R)
    (G.giraudCycle_effective b R)

end PositiveResidues

end CanonicalGeometry
end QHD.StacksBridge

end
