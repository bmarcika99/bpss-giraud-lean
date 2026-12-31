import QHD.CanonicalLocal
import QHD.StacksBridge.CrossingValues
import QHD.Algebra.GraphBridge
import QHD.Log.CotangentCoordinates
import QHD.StacksBridge.CanonicalResidues
import QHD.StacksBridge.ForestComparison

/-! # A resolution criterion with untwisted frames and local crossing data

The nonzero-residue comparison uses exactness on H⁰ for the intrinsic
normal and tangent maps. At the zero block the polynomial data refer to
actual component restrictions. No global section comparison, normalization sequence,
or identification of the twisted normal map is requested. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

structure CanonicalGeometry (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (M : Intersection ι) (O S L : X.Modules)
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (H : Type w') [Field H] [Algebra K H] where
  connected : M.supportGraph.Connected
  acyclic : M.supportGraph.IsAcyclic
  nodes : TwoNodes M
  rational : Subsingleton (fieldH ρ f 1 O)
  component : ι → EmbeddedLine ρ f
  structureTwists : ComponentTwists component E M O 0
  logTwists : ComponentTwists component E M L (logDegree M)
  normal : ComponentSequences E O S L
  z : RCycle ι
  adjunction : M.IsAnticanonical z
  coordinates : QHD.Log.Coordinates K H
  n : ℕ
  hn : (n : H) ≠ 0
  value : H
  nonzero : value ≠ 0
  atlas : QHD.Log.Atlas (coordinates.plane n hn value nonzero) (Intersection.logClass z)
  cover : OpenCech.RationalPair ρ f E O S L atlas
  pairs : cover.Pairs
  ordinary : cover.Exhausts
  disjoint : OpenCech.Forest.DisjointOffEdges E M
  coreData : OpenCech.CoreCharts ρ f M normal cover.opens
  marked : ForestMarks ρ f M z normal cover.opens

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

open QHD.Numerical.Intersection

namespace CanonicalGeometry

variable (G : CanonicalGeometry ρ f E M O S L H)

include G

theorem trivialLine :
    ProjectiveLineRestrictions ρ f E M O 0 := G.structureTwists.restrictions

theorem determinant :
    ProjectiveLineRestrictions ρ f E M L (logDegree M) := G.logTwists.restrictions

theorem finiteS :
    ComponentsFinite ρ f E S :=
  components_finite_of_normal ρ f E (components_finite_of_p1 ρ f E G.trivialLine)
    (components_finite_of_p1 ρ f E G.determinant) G.normal

theorem unit : UnitSection ρ f E O :=
  G.pairs.units (G.cover.visible G.structureTwists) G.ordinary

theorem core [CharZero K] (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    CoreCoordinates ρ f E M S :=
  (G.cover.coreEvaluation G.coreData G.trivialLine G.determinant).coordinates G.trivialLine G.determinant
    (M.cutConnected_of_connected G.connected) G.nodes R.simple (abc_diagonal_bounds b R).1

theorem initial [CharZero K] (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (dimensions ρ f E S).im 0 M.innerCycle = 0 := by
  apply image_zero (restriction ρ f E S 0 M.innerCycle)
  intro x
  obtain ⟨a,t,h⟩ := G.core b R x
  exact h (t.vanish (M.cutConnected_of_connected G.connected) (abc_diagonal_bounds b R).1 G.nodes)

theorem units :
    (dimensions ρ f E O).Constants := by
  intro D hD hn
  have a := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine)
  letI := (block_finite ρ f E O a (B := 0) le_rfl hD).1
  exact image_pos (restriction ρ f E O 0 D)
    (restriction_witness ρ f E O G.unit D hD hn)

theorem images (z : RCycle ι) (hz : M.IsAnticanonical z) :
    CycleDimensions.NonzeroImages M z (dimensions ρ f E S) (dimensions ρ f E O) := by
  have he := M.anticanonical_unique hz G.adjunction
  subst z
  exact G.pairs.images (G.cover.visible G.structureTwists) G.ordinary
    G.adjunction G.determinant G.trivialLine G.normal

theorem conormal (R : MatrixRealization g k.finalWeight M)
    (simple : ∀ i j, M.Adjacent i j → M.entry i j = 1)
    (z : RCycle ι) (hz : M.IsAnticanonical z) :
    (dimensions ρ f E S).q0 (beforeZeros M z) (zeroBlock M z) ≤
    (dimensions ρ f E O).q0 (beforeZeros M z) (zeroBlock M z) := by
  have a := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine)
  have b := layers_finite_of_components ρ f E S G.finiteS
  have hB := beforeZeros_nonneg M z
  have hD := zeroBlock_nonneg M z
  letI hO := (block_finite ρ f E O a hB hD).1
  letI hS := (block_finite ρ f E S b hB hD).1
  obtain ⟨Z,⟨A₀⟩⟩ := G.cover.forestZero G.marked G.adjunction R.simple
    (M.cutConnected_of_connected G.connected) G.nodes
    (M.leafPeelable_of_support_acyclic G.acyclic) G.disjoint z hz
  exact A₀.bound simple (M.leafPeelable_of_support_acyclic G.acyclic)

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- TerminalCover.normal with the atlas taken directly from the pair.
No all-twists DivisorialModel is needed to form this Čech complex. -/
theorem thickening (r : ExceptionalFamily f E) {W D : ICycle ι}
    (hW : 0 ≤ W) (hp : ∀ i, 0 < residue (logClass G.z) W i) (h : 0 ≤ D) :
    HasNormalCharts (residue (logClass G.z) W)
      (fieldH ρ f 1 (onCycle E L W D)) (fieldH ρ f 1 (onCycle E S W D))
      (fieldH ρ f 1 (onCycle E O W D)) := by
  let a := G.pairs.layers hW
  let C := G.cover.double hW a
  obtain ⟨d⟩ := C.U.connection_exists
  obtain ⟨e⟩ := C.V.connection_exists
  obtain ⟨l,el,sl⟩ := (G.cover.lineModel hW a).ambient.on_cycle r h
  obtain ⟨s,es,ss⟩ := (G.cover.fieldModel hW a).ambient.on_cycle r h
  obtain ⟨o,eo,so⟩ := (G.cover.functionModel hW a).ambient.on_cycle r h
  exact ⟨⟨d.row.row h,e.row.row h,C.dl.reduce h,C.ds.reduce h,C.do'.reduce h,
    C.square₀ d e h,C.square₁ d e h,l,s,o,el,es,eo,sl,ss,so⟩,
    d.filtered hp C.charts h,e.filtered hp C.overlap h⟩

theorem terminal_bound (r : ExceptionalFamily f E)
    (z : RCycle ι) (W : ICycle ι) (hz : M.IsAnticanonical z)
    (hp : ∀ i, 0 < residue (logClass z) W i)
    (hW : 0 ≤ W) :
    (dimensions ρ f E S).h W ≤ (dimensions ρ f E L).h W + (dimensions ρ f E O).h W := by
  obtain ⟨l,hl⟩ := stable_equiv ρ f E L r W
  obtain ⟨s,hs⟩ := stable_equiv ρ f E S r W
  obtain ⟨o,ho⟩ := stable_equiv ρ f E O r W
  let n := l + s + o + 1
  obtain ⟨el⟩ := hl n (by unfold n; omega)
  obtain ⟨es⟩ := hs n (by unfold n; omega)
  obtain ⟨eo⟩ := ho n (by unfold n; omega)
  letI hL := (block_finite ρ f E L
    (layers_finite_of_components ρ f E L (components_finite_of_p1 ρ f E G.determinant))
    hW (uniform_nonneg n)).2
  letI hS := (block_finite ρ f E S (layers_finite_of_components ρ f E S G.finiteS)
    hW (uniform_nonneg n)).2
  letI hO := (block_finite ρ f E O
    (layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E G.trivialLine))
    hW (uniform_nonneg n)).2
  have he := M.anticanonical_unique hz G.adjunction
  subst z
  have h := terminal_dimension hp (G.thickening r hW hp (uniform_nonneg n))
  rw [← el.finrank_eq, ← es.finrank_eq, ← eo.finrank_eq] at h
  change (Module.finrank K (fieldH ρ f 1 (twisted E S W)) : ℤ) ≤
    (Module.finrank K (fieldH ρ f 1 (twisted E L W)) : ℤ) +
      (Module.finrank K (fieldH ρ f 1 (twisted E O W)) : ℤ)
  exact_mod_cast h

/-- The technical inequality for the actual H¹ of S, conditional on
the indicated geometric data. No input is a bound on that dimension. -/
theorem bound [CharZero K] (r : ExceptionalFamily f E)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 := by
  have a := components_finite_of_p1 ρ f E G.trivialLine
  have c := components_finite_of_p1 ρ f E G.determinant
  have o := dimensions_valid ρ f E O r (layers_finite_of_components ρ f E O a)
  have l := dimensions_valid ρ f E L r (layers_finite_of_components ρ f E L c)
  have s := dimensions_valid ρ f E S r (layers_finite_of_components ρ f E S G.finiteS)
  have rat : (dimensions ρ f E O).h 0 = 0 := by
    rw [dimensions_origin]
    letI : Subsingleton (fieldH ρ f 1 O) := G.rational
    letI : Finite (fieldH ρ f 1 O) := Finite.of_subsingleton
    unfold hDim
    rw [Module.finrank_zero_iff.mpr G.rational, Int.ofNat_zero]
  have simple : ∀ i j, M.Adjacent i j → M.entry i j = 1 := by
    intro i j h
    simpa only [offWeight, if_neg h.1] using R.simple i j h
  have hnode : ∃ i, 3 ≤ M.valency i := by
    obtain ⟨i,_,_,hi,_⟩ := G.nodes
    exact ⟨i,hi⟩
  have hc := M.cutConnected_of_connected G.connected
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b R
  rw [← dimensions_origin ρ f E S]
  apply CycleDimensions.abc_obstruction_bound b R s l o (dimensions_additive ρ f E r a c G.normal)
    (dimensions_line ρ f E r G.trivialLine) (dimensions_line ρ f E r G.determinant)
    rat G.units hc hnode (G.initial b R) G.images (G.conormal (k := k) R simple)
  intro z W hz hw hp
  exact G.terminal_bound r z W hz hp
    (M.log_feasible_nonneg (M.anticanonical_pos hz hc hd hs) hw.1)

end CanonicalGeometry
end QHD.StacksBridge

#print axioms QHD.StacksBridge.CanonicalGeometry.images
#print axioms QHD.StacksBridge.CanonicalGeometry.conormal
#print axioms QHD.StacksBridge.CanonicalGeometry.thickening
#print axioms QHD.StacksBridge.CanonicalGeometry.bound
