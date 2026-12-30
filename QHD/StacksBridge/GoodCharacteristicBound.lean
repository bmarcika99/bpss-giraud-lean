import QHD.Lattice.RealizedTree
import QHD.StacksBridge.ParameterData
import QHD.Geometry.LogComparison
import QHD.StacksBridge.GoodCharacteristicRationalCover
import QHD.StacksBridge.GoodCharacteristicForest
import QHD.StacksBridge.DegreeZeroLifting

/-! # The good-characteristic Giraud argument from parameter geometry

All arithmetic restrictions are obtained from the finite graph certificate.
The zero-residue block and terminal cohomology are proved from the
existing component data and rational pair. `ABCGoodCharacteristic` builds
these data from the intrinsic resolution. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Lattice
open QHD.Geometry.CoreMatching

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {Y : ι → EmbeddedLine ρ f} {O S L : X.Modules}
    {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

namespace ParameterGeometry

variable (G : ParameterGeometry ρ f E M Y O S L H)

include G in
/-- The logarithmic tangent H^1 is finite independently of the residue
arithmetic. Use the actual component restriction sequences and the
origin of the exceptional twists. -/
theorem logarithmic_h1_finite (r : ExceptionalFamily f E) :
    FiniteDimensional K (fieldH ρ f 1 S) := by
  have a := components_finite_of_p1 ρ f E G.structureTwists.restrictions
  have c := components_finite_of_p1 ρ f E G.logTwists.restrictions
  have d := components_finite_of_normal ρ f E a c (G.lifts.pairs G.logTwists).sequences
  letI : FiniteDimensional K (fieldH ρ f 1 (twisted E S 0)) :=
    twisted_finite ρ f E S r (layers_finite_of_components ρ f E S d) (B := 0) le_rfl
  exact Module.Finite.equiv (fieldEquiv ρ f 1 (OpenCech.Pluri.origin E S))

/-- Assemble the three residue comparisons using exactly the bounded
Giraud paths and the graph-dependent terminal correction. -/
theorem goodCharacteristic_bound (r : ExceptionalFamily f E)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    {W T : ICycle ι} (hw : M.LeastFeasible (logClass M.canonicalCycle) W)
    (hT : 0 ≤ T) (hcor : ∀ i, M.irow T i ≤ -max 0 (M.irow W i))
    {x i y : ι} {p q : ℤ} (chain : CoreChain M x i y p q)
    (hx : 3 ≤ M.valency x) (hy : 3 ≤ M.valency y)
    (hbad : (M.geometricBadInteger G.power.extra W T q : K) ≠ 0) :
    (hDim ρ f 1 S : ℤ) + M.matrixFramingSum ≤ 0 := by
  have hgc := (M.geometricBadInteger_factors G.power.extra W T q hbad).2
  obtain ⟨hq,hprincipal,hres⟩ := M.goodCharacteristicInteger_factors G.power.extra W T q hgc
  let triv := G.structureTwists.restrictions
  let det := G.logTwists.restrictions
  let pairs := G.lifts.pairs G.logTwists
  let normal := pairs.sequences
  have a := components_finite_of_p1 ρ f E triv
  have c := components_finite_of_p1 ρ f E det
  have d := components_finite_of_normal ρ f E a c normal
  have o := dimensions_valid ρ f E O r (layers_finite_of_components ρ f E O a)
  have l := dimensions_valid ρ f E L r (layers_finite_of_components ρ f E L c)
  have s := dimensions_valid ρ f E S r (layers_finite_of_components ρ f E S d)
  have ol := dimensions_line ρ f E r triv
  have ll := dimensions_line ρ f E r det
  have rat : (dimensions ρ f E O).h 0 = 0 := by
    rw [dimensions_origin]
    letI : Subsingleton (fieldH ρ f 1 O) := G.rational
    letI : Finite (fieldH ρ f 1 O) := Finite.of_subsingleton
    unfold hDim
    rw [Module.finrank_zero_iff.mpr G.rational, Int.ofNat_zero]
  have visible := G.cover.visible G.structureTwists
  have units : (dimensions ρ f E O).Constants := by
    intro D hD hn
    letI := (block_finite ρ f E O (layers_finite_of_components ρ f E O a) (B := 0) le_rfl hD).1
    exact image_pos (restriction ρ f E O 0 D)
      (restriction_witness ρ f E O (pairs.units visible G.ordinary) D hD hn)
  have hr := CycleDimensions.rational o ol rat units
  have hc := M.cutConnected_of_connected (b.realized_connected R)
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b R
  have hz := M.canonicalCycle_spec
  have hzpos := M.anticanonical_pos hz hc hd hs
  have hnode : ∃ j, 3 ≤ M.valency j := ⟨x,hx⟩
  have hW := M.log_feasible_nonneg hzpos hw.1
  have simple : ∀ i j, M.Adjacent i j → M.entry i j = 1 := by
    intro i j h
    simpa only [offWeight,if_neg h.1] using R.simple i j h
  have forest := M.leafPeelable_of_support_acyclic (b.realized_tree R).isAcyclic
  have initial : (dimensions ρ f E S).im 0 M.innerCycle = 0 := by
    apply image_zero (restriction ρ f E S 0 M.innerCycle)
    intro u
    obtain ⟨coeff,matching,detect⟩ :=
      (G.cover.coreEndpointEvaluation G.coreData triv det).coordinates triv det hc G.nodes R.simple hd u
    exact detect (CoreChain.vanish matching hc chain hx hy hq)
  have images : CycleDimensions.NonzeroImagesBelow M M.canonicalCycle W
      (dimensions ρ f E S) (dimensions ρ f E O) := by
    intro D j hD hp hn hj
    have he := (inner_nonneg M).trans hD
    have hne : (D j : ℚ) ≠ logClass M.canonicalCycle j :=
      fun h => hn (sub_eq_zero.mpr h)
    exact pairs.image_over visible G.ordinary det triv normal he hp
      (M.residueOver_ne_zero_of_step G.power.extra W T D hT he hres j hj hne)
  have conormal : (dimensions ρ f E S).q0 (beforeZeros M M.canonicalCycle) (zeroBlock M M.canonicalCycle) ≤
      (dimensions ρ f E O).q0 (beforeZeros M M.canonicalCycle) (zeroBlock M M.canonicalCycle) := by
    have hB := beforeZeros_nonneg M M.canonicalCycle
    have hD := zeroBlock_nonneg M M.canonicalCycle
    letI := (block_finite ρ f E O (layers_finite_of_components ρ f E O a) hB hD).1
    letI := (block_finite ρ f E S (layers_finite_of_components ρ f E S d) hB hD).1
    exact G.cover.forest_bound_over G.marked hz R.simple hc G.nodes forest G.disjoint hprincipal
  have hdeg : ∀ j, M.irow W j ≤ logDegree M j := by
    intro j
    have hh := hw.1 j
    rw [M.row_sub,M.row_cast,M.logClass_row hz] at hh
    have hle := sub_nonpos.mp hh
    change M.irow W j ≤ 2 - M.valency j
    exact_mod_cast hle
  rw [← dimensions_origin ρ f E S]
  apply CycleDimensions.abc_obstruction_bound_bounded b R s l o
    (dimensions_additive ρ f E r a c normal) ol ll rat units hc hnode initial hz hw images conormal
  intro hpos
  exact pairs.terminal_bound_over r triv det normal hr hW hT hdeg hcor hres
    (fun j => sub_pos.mp (hpos j))

end ParameterGeometry
end QHD.StacksBridge
