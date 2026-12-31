import QHD.StacksBridge.ComplexAffineCharts
import QHD.StacksBridge.EmbeddingGenerators
import Mathlib.Topology.Bases

/-! # Compactness and separation in projective coordinates

The standard chart maps use the ratios of the given hyperplane sections.
The part of each chart where all those ratios have norm at most one is
compact. These parts cover, by choosing a largest coordinate.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 370000

variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))
  (b : complexSpec ⟶ Spec (.of K))

theorem projective_separated (hp : HasProjectiveEmbedding K X) : T2Space (Point p b) := by
  constructor
  intro x y hxy
  obtain ⟨U, hU, h⟩ := exists_affine_open_of_projective_embedding hp
    ((Set.finite_singleton (center y)).insert (center x))
  have hx : center x ∈ U := h (by simp)
  have hy : center y ∈ U := h (by simp)
  have ne : ∃ s : Γ(X,U), value x.hom hx s ≠ value y.hom hy s := by
    by_contra! e
    exact hxy (affine_point_ext hU hx hy e)
  obtain ⟨s, hs⟩ := ne
  obtain ⟨A, B, ho, ho', ha, hb, hd⟩ := t2_separation hs
  refine ⟨window p b U s A, window p b U s B, window_open p b U s ho,
    window_open p b U s ho', ⟨hx, ha⟩, ⟨hy, hb⟩, Set.disjoint_left.mpr ?_⟩
  rintro z ⟨hz, hza⟩ ⟨_, hzb⟩
  exact Set.disjoint_left.mp hd hza hzb

variable {L : X.Modules} [IsInvertibleModule X L] {ι : Type} (s : ι → Γ(L,⊤))

/-- The nonvanishing test uses no irreducibility hypothesis, so it
also applies on a reducible scalar extension. -/
theorem ratio_nonzero (x : Point p b) (i j : ι) (hi : center x ∈ nvCover s i) :
    value x.hom hi (ratio s i j) ≠ 0 ↔ center x ∈ nvCover s j := by
  have e : ratio s i j = Stacks.NonvanishingOpen.trivTop
      (Stacks.TensorPowerTrivialize.trivializationOfSection L (s i) le_rfl) (s j) :=
    eq_of_smul_eq_smul (s i) le_rfl ((ratio_smul s i j).trans
      (Stacks.TensorPowerTrivialize.resTop_eq_ratio_smul L (s i) (s j) le_rfl))
  have h : X.basicOpen (ratio s i j) = nvCover s j ⊓ nvCover s i := by
    rw [e]
    exact SetLike.coe_injective
      (Stacks.TensorPowerTrivialize.nonvanishingLocus_inter_eq_basicOpen L (s i) (s j) le_rfl).symm
  rw [← value_basic, h]
  exact ⟨fun h' => h'.1, fun hj => ⟨hj, hi⟩⟩

theorem ratio_transition (x : Point p b) (i j k : ι)
    (hi : center x ∈ nvCover s i) (hj : center x ∈ nvCover s j) :
    value x.hom hi (ratio s i k) =
      value x.hom hi (ratio s i j) * value x.hom hj (ratio s j k) := by
  let W := nvCover s i ⊓ nvCover s j
  have hx : center x ∈ W := ⟨hi, hj⟩
  have e := congrArg (value x.hom hx) (ratio_cocycle s
    (inf_le_left : W ≤ nvCover s i) (inf_le_right : W ≤ nvCover s j) k)
  unfold resO at e
  rw [map_mul, value_res, value_res, value_res] at e
  exact e

theorem bounded_ratios [Fintype ι] (cover : ∀ x : X, ∃ i, x ∈ nvCover s i)
    (x : Point p b) :
    ∃ (j : ι) (hj : center x ∈ nvCover s j), ∀ k, ‖value x.hom hj (ratio s j k)‖ ≤ 1 := by
  obtain ⟨i, hi⟩ := cover (center x)
  let r (k : ι) := value x.hom hi (ratio s i k)
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => ‖r k‖)
    ⟨i, Finset.mem_univ _⟩
  have hle : 1 ≤ ‖r j‖ := by
    have e : r i = 1 := by unfold r; rw [ratio_self, map_one]
    simpa only [e, norm_one] using hmax i (Finset.mem_univ i)
  have hn : 0 < ‖r j‖ := lt_of_lt_of_le zero_lt_one hle
  have hj := (ratio_nonzero p b s x i j hi).mp (norm_pos_iff.mp hn)
  refine ⟨j, hj, ?_⟩
  intro k
  have hm : ‖r k‖ ≤ ‖r j‖ := hmax k (Finset.mem_univ k)
  have e : r k = r j * value x.hom hj (ratio s j k) := ratio_transition p b s x i j k hi hj
  rw [e, norm_mul] at hm
  exact (mul_le_mul_iff_right₀ hn).mp (hm.trans_eq (mul_one _).symm)

def box (ι : Type) : Set (ι → ℂ) := {z | ∀ k, z k ∈ Metric.closedBall (0 : ℂ) 1}

theorem box_compact (ι : Type) : IsCompact (box ι) :=
  isCompact_pi_infinite (s := fun _ : ι => Metric.closedBall (0 : ℂ) 1)
    (fun _ => isCompact_closedBall _ _)

def chartPart (i : ι) : Set (Point p b) :=
  (Subtype.val : domain p b (nvCover s i) → Point p b) ''
    (coordinates p b (ratio s i) ⁻¹' box ι)

theorem chartPart_compact (hs : ChartGenerators p s) (i : ι) : IsCompact (chartPart p b s i) := by
  have onto := presentation_surjective p (ratio s i) (hs.2.2 i)
  have e := coordinates_closedEmbedding p b (ratio s i) (hs.2.1 i) onto
  exact (e.isCompact_preimage (box_compact ι)).image continuous_subtypeVal

theorem chartParts_cover [Fintype ι] (hs : ChartGenerators p s) :
    (⋃ i, chartPart p b s i) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨j, hj, h⟩ := bounded_ratios p b s hs.1 x
  refine Set.mem_iUnion.mpr ⟨j, ⟨x, hj⟩, ?_, rfl⟩
  intro k
  change value x.hom hj (ratio s j k) ∈ Metric.closedBall (0 : ℂ) 1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact h k

theorem compact_of_chartGenerators [Fintype ι] (hs : ChartGenerators p s) :
    CompactSpace (Point p b) := by
  apply isCompact_univ_iff.mp
  rw [← chartParts_cover p b s hs]
  exact isCompact_iUnion (chartPart_compact p b s hs)

theorem countable_of_chartGenerators [Fintype ι] (hs : ChartGenerators p s) :
    SecondCountableTopology (Point p b) := by
  let D (i : ι) := (domain p b (nvCover s i) : Set (Point p b))
  letI : ∀ i, SecondCountableTopology (D i) := fun i =>
    (coordinates_closedEmbedding p b (ratio s i) (hs.2.1 i)
      (presentation_surjective p (ratio s i) (hs.2.2 i))).isEmbedding.secondCountableTopology
  apply secondCountableTopology_of_countable_cover (U := D)
    (fun i => (domain p b (nvCover s i)).isOpen)
  exact Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr (hs.1 (center x))

end QHD.StacksBridge.Analytification
