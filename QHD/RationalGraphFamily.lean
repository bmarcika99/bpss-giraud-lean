import QHD.ResolutionFamily
import QHD.Numerical.FundamentalCycle
import QHD.StacksBridge.GraphRationality
import QHD.StacksBridge.GenusComparison

/-! # The obstruction for rational ABC graphs with at least two nodes

Graph rationality is sufficient to construct the required vanishing on
the actual resolution. The final theorem also accepts a computation of
the fundamental cycle. The comparison data alone do not include a
Milnor-fibre bound on the geometric genus.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData}
    {f : X ⟶ Spec (.of A)} [IsIntegral X]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K A] [IsNoetherianRing A] [IsProper f]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

/-- The equivalence holds for every realized ABC graph, without
a node count or a smoothing hypothesis. -/
theorem resolution_rational_iff [IsLocalRing A] (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : TangentCharts C E M V) :
    M.RationalNumerical ↔ Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨i,_⟩ := (SimpleGraph.connected_iff_exists_forall_reachable M.supportGraph).mp
    (b.realized_connected a)
  have snc := OpenCech.Crossings.transverse D i
    (abc_diagonal_bounds b a).1 (b.realized_tree a).isAcyclic a.simple
  exact OpenCech.Pluri.numerical_iff_vanishing snc r

theorem rational_graph_bound [IsLocalRing A] (b : Built k g m)
    (a : MatrixRealization g k.finalWeight M) (r : ExceptionalFamily f E)
    (D : TangentCharts C E M V) (nodes : TwoNodes M) (hr : M.RationalNumerical) :
    (hDim (algebraMap K A) f 1
      (PluricanonicalGeometry.of_resolution b a D nodes
        ((resolution_rational_iff b a r D).mp hr)).logSheaf : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  resolution_bound b a r D nodes ((resolution_rational_iff b a r D).mp hr)

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem rational_graph_iff_no_jump (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F) :
    M.RationalNumerical ↔ W.chiO = Z.chiO :=
  (resolution_rational_iff b a r D).trans U.no_jump_iff.symm

theorem rational_graph_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (hr : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  exact resolution_betti_two b a r D nodes ((resolution_rational_iff b a r D).mp hr) P U hf ht

theorem no_qhd_rational_graph_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (hr : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  exact no_qhd_resolution_family b a r D nodes ((resolution_rational_iff b a r D).mp hr) P U disk

/-- A disk in the comparison data would require both a positive
geometric genus and a large tangent cohomology group. This statement
does not impose a rationality hypothesis. -/
theorem disk_genus_obstruction (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) :
    0 < hDim (algebraMap K A) f 1 (structureModule X) ∧
    1 + 14 * (hDim (algebraMap K A) f 1 (structureModule X) : ℤ) +
      2 * (Fintype.card ι : ℤ) ≤
      (hDim (algebraMap K A) f 1 (tangentSheaf (resolutionOver (algebraMap K A) f)) : ℤ) := by
  constructor
  · have hne : W.chiO ≠ Z.chiO := fun he =>
      no_qhd_rational_graph_family b a r D nodes
        ((rational_graph_iff_no_jump b a r D P U).mpr he) P U disk
    have h := U.structure_jump
    omega
  · letI : Nontrivial (liftingQuotient π t) := P.defect
    letI : FiniteDimensional K (liftingQuotient π t) := U.tangent_jump.1
    have hp : 0 < Module.finrank K (liftingQuotient π t) := Module.finrank_pos
    have h := U.lifting_with_genus disk.finite (disk.2 4 (by decide))
    rw [disk.euler] at h
    omega

/-- Finite graph input. Begin at a single component and stop when
all intersections are nonpositive. -/
theorem no_qhd_fundamental_cycle (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : TangentCharts C E M V) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  exact no_qhd_rational_graph_family b a r D nodes
    ((M.rational_iff_runLaufer hc test).mpr rfl) P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.resolution_rational_iff
#print axioms QHD.StacksBridge.rational_graph_bound
#print axioms QHD.StacksBridge.rational_graph_iff_no_jump
#print axioms QHD.StacksBridge.rational_graph_betti_two
#print axioms QHD.StacksBridge.no_qhd_rational_graph_family
#print axioms QHD.StacksBridge.disk_genus_obstruction
#print axioms QHD.StacksBridge.no_qhd_fundamental_cycle
