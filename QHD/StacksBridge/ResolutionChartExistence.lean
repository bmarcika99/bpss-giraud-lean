import QHD.StacksBridge.CartierCharts
import QHD.StacksBridge.FullExceptionalDivisor
import QHD.StacksBridge.ResolutionIntegrality
import QHD.StacksBridge.CartierVanishing
import QHD.Lattice.FinalWeights
import QHD.Lattice.RealizedTree
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! # Intrinsic resolution chart existence

Construction-only part of the resolution geometry. The earlier conditional
smoothing theorems import these declarations from their original modules. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Lattice OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {E : ι → X.IdealSheafData} {f : X ⟶ Spec (.of A)}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

theorem exists_resolution_charts_cartier [Infinite K] {ρ : K →+* A}
    {C : ι → EmbeddedLine ρ f} (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : CartierConfiguration C E M) (rat : M.RationalNumerical) :
    ∃ (C' : ι → EmbeddedLine ρ f) (V : Cover X), Nonempty (TangentCharts C' E M V) := by
  obtain ⟨i,_⟩ := (SimpleGraph.connected_iff_exists_forall_reachable M.supportGraph).mp
    (b.realized_connected a)
  letI : Nonempty ι := ⟨i⟩
  exact exists_tangent_charts_cartier r D (abc_diagonal_bounds b a).1
    (M.cutConnected_of_connected (b.realized_connected a)) rat a.simple
    (M.leafPeelable_of_support_acyclic (b.realized_tree a).isAcyclic)

/-- Construct the same resolution charts using only a finite number
of distinct ground-field scalars. -/
theorem exists_resolution_charts_cartier_of_enoughScalars {ρ : K →+* A}
    {C : ι → EmbeddedLine ρ f}
    (many : QHD.GoodCharacteristic.EnoughScalars K ((Fintype.card ι)^2+1))
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : CartierConfiguration C E M)
    (rat : M.RationalNumerical) :
    ∃ (C' : ι → EmbeddedLine ρ f) (V : Cover X), Nonempty (TangentCharts C' E M V) := by
  obtain ⟨i,_⟩ := (SimpleGraph.connected_iff_exists_forall_reachable M.supportGraph).mp
    (b.realized_connected a)
  letI : Nonempty ι := ⟨i⟩
  exact exists_tangent_charts_cartier_of_enoughScalars many r D (abc_diagonal_bounds b a).1
    (M.cutConnected_of_connected (b.realized_connected a)) rat a.simple
    (M.leafPeelable_of_support_acyclic (b.realized_tree a).isAcyclic)

omit [IsProper f] in
theorem exists_resolution_charts_of_full_exceptional_divisor_of_enoughScalars
    {ρ : K →+* A} {Y : ι → EmbeddedLine ρ f}
    (many : QHD.GoodCharacteristic.EnoughScalars K ((Fintype.card ι)^2+1))
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor Y M) (rat : M.RationalNumerical) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X),
      Nonempty (TangentCharts Y' (lineIdeals Y) M V) := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  exact exists_resolution_charts_cartier_of_enoughScalars many b a (H.family proj iso)
    H.configuration rat

/-- The Cartier tangent charts can be constructed directly from the
punctured-fibre isomorphism condition, without separately postulating the
zero-dimensionality of the punctured fibres. -/
theorem exists_resolution_charts_cartier_of_punctured_iso [Infinite K]
    {ρ : K →+* A} {C : ι → EmbeddedLine ρ f}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : HasProjectiveEmbedding A X)
    (closed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (haway : PuncturedFibreIsomorphisms f)
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (D : CartierConfiguration C E M) (rat : M.RationalNumerical) :
    ∃ (C' : ι → EmbeddedLine ρ f) (V : Cover X),
      Nonempty (TangentCharts C' E M V) := by
  let r : ExceptionalFamily f E :=
    ExceptionalFamily.of_punctured_fibre_isomorphisms f E proj closed haway support
  exact exists_resolution_charts_cartier b a r D rat

omit [IsProper f] in
theorem exists_resolution_charts_of_full_exceptional_divisor [Infinite K]
    {ρ : K →+* A} {Y : ι → EmbeddedLine ρ f}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor Y M) (rat : M.RationalNumerical) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X),
      Nonempty (TangentCharts Y' (lineIdeals Y) M V) := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  exact exists_resolution_charts_cartier b a (H.family proj iso) H.configuration rat

/-- The diagonal bounds ensure nonemptiness. Connectivity identifies
the ambient component containing all exceptional curves. -/
theorem resolution_integral_cartier {ρ : K →+* A} {Y : ι → EmbeddedLine ρ f}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M) : IsIntegral X := by
  obtain ⟨neg,i,_⟩ := abc_diagonal_bounds b a
  letI : Nonempty ι := ⟨i⟩
  exact r.integral_of_connected D neg (M.cutConnected_of_connected (b.realized_connected a))

omit [IsProper f] in
theorem resolution_normal_of_full_exceptional_divisor [Infinite K]
    {ρ : K →+* A} {Y : ι → EmbeddedLine ρ f}
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor Y M) (rat : M.RationalNumerical) :
    AlgebraicGeometry.IsNormal X := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  obtain ⟨Y',V,⟨G⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  exact ⟨r.stalk_domain H.configuration,G.normal r⟩


end QHD.StacksBridge
