import QHD.StacksBridge.HomogeneousCoordinates
import QHD.StacksBridge.DivisorialGerms
import QHD.StacksBridge.AffineIsoDescent
import StacksFrontier.AlgebraicGeometry.ProjectiveFromSections.Ratio
import StacksFrontier.AlgebraicGeometry.TensorPowerTrivialize.SchemeModule

/-! # Homogeneous coordinates in a single rational trivialization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {L : X.Modules} [IsInvertibleModule X L] {ι : Type*} {s : ι → Γ(L, ⊤)}
  {U V W : X.Opens}

theorem meets_eta (U : X.Opens) [Nonempty U] : genericPoint X ∈ U :=
  ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)

theorem meet_nonempty (U V : X.Opens) [Nonempty U] [Nonempty V] :
    Nonempty ↥(U ⊓ V) := ⟨⟨genericPoint X, meets_eta U, meets_eta V⟩⟩

/-- The projective coordinates on X, written before choosing a rational
trivialization. The generation condition is on functions in degree zero. -/
def ChartGenerators (p : X ⟶ Spec (.of K)) (s : ι → Γ(L, ⊤)) : Prop :=
  (∀ x : X, ∃ i, x ∈ nvCover s i) ∧ (∀ i, IsAffineOpen (nvCover s i)) ∧
  ∀ i (T : Subring Γ(X, nvCover s i)),
    (∀ a, p.appLE ⊤ (nvCover s i) le_top a ∈ T) → (∀ j, ratio s i j ∈ T) → T = ⊤

theorem ratio_open (s : ι → Γ(L, ⊤)) (i j : ι) :
    X.basicOpen (ratio s i j) = nvCover s j ⊓ nvCover s i := by
  have e : ratio s i j = Stacks.NonvanishingOpen.trivTop
      (Stacks.TensorPowerTrivialize.trivializationOfSection L (s i) le_rfl) (s j) :=
    eq_of_smul_eq_smul (s i) le_rfl ((ratio_smul s i j).trans
      (Stacks.TensorPowerTrivialize.resTop_eq_ratio_smul L (s i) (s j) le_rfl))
  rw [e]
  exact SetLike.coe_injective
    (Stacks.TensorPowerTrivialize.nonvanishingLocus_inter_eq_basicOpen L (s i) (s j) le_rfl).symm

/-- The trivialization is only at the generic point. For every nonempty
standard open the rational quotient is the germ of its ordinary ratio. -/
def RationalLabels (s : ι → Γ(L, ⊤)) (a : ι → X.functionField) : Prop :=
  (∀ i, a i ≠ 0 ↔ Nonempty (nvCover s i)) ∧
  ∀ i (hi : Nonempty (nvCover s i)) j,
    @generic X _ (nvCover s i) hi (ratio s i j) = (a i)⁻¹ * a j

theorem rational_labels (h : ∀ x : X, ∃ i, x ∈ nvCover s i) :
    ∃ a : ι → X.functionField, RationalLabels s a := by
  obtain ⟨r, hr⟩ := h (genericPoint X)
  letI : Nonempty (nvCover s r) := ⟨⟨_, hr⟩⟩
  let a := fun j => generic X (nvCover s r) (ratio s r j)
  have he (i : ι) : a i ≠ 0 ↔ Nonempty (nvCover s i) := by
    have hu : genericPoint X ∈ X.basicOpen (ratio s r i) ↔ IsUnit (a i) :=
      X.mem_basicOpen' (ratio s r i) (⟨genericPoint X, hr⟩ : nvCover s r)
    rw [ratio_open, isUnit_iff_ne_zero] at hu
    exact hu.symm.trans ⟨fun hi => ⟨⟨_, hi.1⟩⟩, fun hi => ⟨meets_eta _, hr⟩⟩
  refine ⟨a, he, fun i hi j => ?_⟩
  let W := nvCover s r ⊓ nvCover s i
  letI : Nonempty W := meet_nonempty _ _
  have f := congrArg (generic X W) (ratio_cocycle s
    (inf_le_left : W ≤ nvCover s r) (inf_le_right : W ≤ nvCover s i) j)
  unfold resO at f
  rw [map_mul, generic_res, generic_res, generic_res] at f
  calc
    generic X (nvCover s i) (ratio s i j) =
        (a i)⁻¹ * ((a i) * generic X (nvCover s i) (ratio s i j)) := by
          rw [← mul_assoc, inv_mul_cancel₀ ((he i).mpr hi), one_mul]
    _ = (a i)⁻¹ * a j := by rw [← f]

variable {a : ι → X.functionField}

theorem label_support (ha : RationalLabels s a) {i j k : ι}
    (h : a j * a k = a i * a i) : nvCover s i ≤ nvCover s j ⊓ nvCover s k := by
  intro x hx
  letI : Nonempty (nvCover s i) := ⟨⟨x, hx⟩⟩
  have hn := (ha.1 i).mpr inferInstance
  have e : ratio s i j * ratio s i k = 1 := by
    apply generic_injective (X := X) (nvCover s i)
    rw [map_mul, ha.2 i _ j, ha.2 i _ k, mul_mul_mul_comm, h,
      ← pow_two, ← pow_two, ← mul_pow, inv_mul_cancel₀ hn, one_pow, map_one]
  have hm : x ∈ X.basicOpen (ratio s i j * ratio s i k) := by
    rw [e, X.basicOpen_one]
    exact hx
  rw [X.basicOpen_mul, ratio_open, ratio_open] at hm
  exact ⟨hm.1.1, hm.2.1⟩

/-- Reindex by the distinct nonzero values, retaining all opens. The
square condition also handles duplicate pure tensors in the Segre system. -/
theorem finite_nonzero_labels {R : Type*} [Zero R] [Finite ι] (f : ι → R) :
    ∃ (b : Finset R) (j : ↥b → ι), (∀ x : ↥b, f (j x) = x.val) ∧
      (∀ x : ↥b, x.val ≠ 0) ∧ ∀ i, f i ≠ 0 → f i ∈ b := by
  classical
  let b := (Set.finite_range f).toFinset.erase 0
  have h (x : ↥b) : x.val ≠ 0 ∧ x.val ∈ Set.range f := by
    have hx := Finset.mem_erase.mp x.property
    exact ⟨hx.1, ((Set.finite_range f).mem_toFinset).mp hx.2⟩
  refine ⟨b, fun x => Classical.choose (h x).2, fun x => Classical.choose_spec (h x).2,
    fun x => (h x).1, fun i hi => Finset.mem_erase.mpr ⟨hi, ?_⟩⟩
  exact ((Set.finite_range f).mem_toFinset).mpr ⟨i, rfl⟩

theorem label_span {R : Type*} [CommRing R] [Algebra K R] {f : ι → R}
    {b : Finset R} {j : ↥b → ι} (hj : ∀ x : ↥b, f (j x) = x.val)
    (hb : ∀ i, f i ≠ 0 → f i ∈ b) :
    Submodule.span K (b : Set R) = Submodule.span K (Set.range f) := by
  apply le_antisymm
  · exact Submodule.span_mono fun x hx => ⟨j ⟨x, hx⟩, hj ⟨x, hx⟩⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    by_cases hi : f i = 0
    · rw [hi]; exact Submodule.zero_mem _
    exact Submodule.subset_span (hb i hi)

end QHD.StacksBridge.Noether
