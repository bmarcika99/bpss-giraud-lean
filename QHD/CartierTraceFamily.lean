import QHD.StacksBridge.CartierCharts
import QHD.StacksBridge.FullExceptionalDivisor
import QHD.StacksBridge.ResolutionIntegrality
import QHD.RationalGraphFamily
import StacksFrontier.AlgebraicGeometry.Properties.Normal

/-! # Two-node obstruction without an affine-chart hypothesis

Numerical rationality supplies the vanishing needed for interpolation.
The two-node bound uses the resulting charts on the original resolution.
The deformation and comparison data are unchanged.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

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

variable [Algebra K A] {C : ι → EmbeddedLine (algebraMap K A) f}
    {B : Type u} [CommRing B] [Algebra K B] {π : B →ₐ[K] A} {t : B}
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem rational_graph_iff_no_jump_cartier (r : ExceptionalFamily f E)
    (D : CartierConfiguration C E M) {onto : Function.Surjective π} {T : X.Modules}
    (U : FamilyComparison onto t ι f (structureModule X) T Z₀ Z W F) :
    M.RationalNumerical ↔ W.chiO = Z.chiO :=
  (resolution_rational_iff_cartier r D).trans U.no_jump_iff.symm

variable [Algebra ℚ K] [CharZero K]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]
    {R : Type u} [CommRing R] [IsDomain R]
    [Algebra R B] [Module.Flat R B] [IsNoetherianRing B] [Algebra.EssFiniteType K B]

theorem rational_graph_betti_two_cartier (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : CartierConfiguration C E M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI : IsIntegral X := resolution_integral_cartier b a r D
  obtain ⟨C',V,⟨G⟩⟩ := exists_resolution_charts_cartier b a r D rat
  exact resolution_betti_two b a r G nodes ((resolution_rational_iff_cartier r D).mp rat)
    P U hf ht

theorem no_qhd_rational_graph_family_cartier (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : CartierConfiguration C E M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : IsIntegral X := resolution_integral_cartier b a r D
  obtain ⟨C',V,⟨G⟩⟩ := exists_resolution_charts_cartier b a r D rat
  exact no_qhd_resolution_family b a r G nodes ((resolution_rational_iff_cartier r D).mp rat)
    P U disk

theorem no_qhd_fundamental_cycle_cartier (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : CartierConfiguration C E M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  exact no_qhd_rational_graph_family_cartier b a r D nodes
    ((M.rational_iff_runLaufer hc test).mpr rfl) P U disk

/-- The fundamental-cycle obstruction with the punctured-isomorphism
condition of a resolution in place of the derived exceptional-family
record.  The zero-dimensionality of every punctured fibre is discharged
by `ExceptionalFamily.of_punctured_fibre_isomorphisms`. -/
theorem no_qhd_fundamental_cycle_cartier_of_punctured_iso
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : HasProjectiveEmbedding A X)
    (closed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ 1)
    (haway : PuncturedFibreIsomorphisms f)
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (D : CartierConfiguration C E M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  let r : ExceptionalFamily f E :=
    ExceptionalFamily.of_punctured_fibre_isomorphisms f E proj closed haway support
  exact no_qhd_fundamental_cycle_cartier b a r D nodes i steps test P U disk



omit [IsProper f] in
/-- The Cartier tangent charts from projective resolution data. The
projective embedding, punctured-fibre bounds, and closed-fibre dimension
bound are constructed from the projective morphism and the full exceptional
support equality. -/
theorem exists_resolution_charts_cartier_of_projective_restriction [Infinite K]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hproj : IsProjectiveMorphism f)
    (hIso : IsIso (f ∣_ puncturedSpectrum A))
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (D : CartierConfiguration C E M) (rat : M.RationalNumerical) :
    ∃ (C' : ι → EmbeddedLine (algebraMap K A) f) (V : Cover X),
      Nonempty (TangentCharts C' E M V) := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f hproj
  let r : ExceptionalFamily f E :=
    ExceptionalFamily.of_projective_resolution_components f E hproj hIso support D
  exact exists_resolution_charts_cartier b a r D rat

omit [IsProper f] in
/-- The fundamental-cycle obstruction from projective resolution data.
The exceptional Cartier components are required to exhaust the closed
fibre; all dimension and projectivity consequences are derived. -/
theorem no_qhd_fundamental_cycle_cartier_of_projective_restriction
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hproj : IsProjectiveMorphism f)
    (hIso : IsIso (f ∣_ puncturedSpectrum A))
    (support : ((∏ i, E i).support : Set X) =
      f.base ⁻¹' {IsLocalRing.closedPoint A})
    (D : CartierConfiguration C E M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι)
    (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R)
    (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f hproj
  let r : ExceptionalFamily f E :=
    ExceptionalFamily.of_projective_resolution_components f E hproj hIso support D
  exact no_qhd_fundamental_cycle_cartier b a r D nodes i steps test P U disk

omit [IsProper f] in
theorem no_qhd_rational_graph_of_full_exceptional_divisor
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  exact no_qhd_rational_graph_family_cartier b a (H.family proj iso) H.configuration
    nodes rat P U disk

omit [IsProper f] in
theorem no_qhd_fundamental_cycle_of_full_exceptional_divisor
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  exact no_qhd_rational_graph_of_full_exceptional_divisor b a proj iso H nodes
    ((M.rational_iff_runLaufer hc test).mpr rfl) P U disk

end QHD.StacksBridge
