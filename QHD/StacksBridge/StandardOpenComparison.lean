import QHD.StacksBridge.StandardOpenLayers
import QHD.StacksBridge.ProjectiveDescent

/-! # Comparison of homogeneous pieces with sheaf sections

The input concerns only coordinates on individual opens and their
transition law. No map to global sections, stabilization degree,
or dimension calculation is required.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace QHD.StacksBridge.Noether

open OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 320000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  {R : Type v} [CommRing R] [Algebra K R] {b a : Finset R} {A B : Submodule K R}

/-- The degree-d frame on D₊(x) is x^d. A representative r on this
open and s on D₊(y) agree exactly when r - (y/x)^d s vanishes on
the double intersection modulo the next power of the ideal. -/
def ChartMaps (F : X.Modules) (b : Finset R) (inv : ↥b → R)
    (V : ↥b → X.Opens) (P Q : ↥b → Submodule K R) (d : ℕ) : Prop :=
  ∃ e : ∀ x, P x →ₗ[K] localH p F (V x),
    (∀ x, Function.Surjective (e x)) ∧
    ∀ x y, ∀ r : P x, ∀ s : P y,
      OpenCech.restrict (RingHom.id K) p F (inf_le_left : V x ⊓ V y ≤ V x) (e x r) =
        OpenCech.restrict (RingHom.id K) p F (inf_le_right : V x ⊓ V y ≤ V y) (e y s) ↔
      ∃ k : ℕ, (inv x * y.val) ^ k * (r.val - (inv x * y.val) ^ d * s.val) ∈ Q x

def AffineLayers (F : X.Modules) (A B : Submodule K R) (b : Finset R)
    (inv : ↥b → R) (V : ↥b → X.Opens) (q d : ℕ) : Prop :=
  ChartMaps p F b inv V (fun x => affinePower A B (inv x) q)
    (fun x => affinePower A B (inv x) (q + 1)) d

theorem frame_change {i y j : R} (hj : y * j = 1) (d : ℕ) (r s : R) :
    i ^ d * r - (i * y) ^ d * (j ^ d * s) = i ^ d * (r - s) := by
  rw [← mul_assoc, ← mul_pow, mul_assoc i y j, hj, mul_one, mul_sub]

theorem local_of_affine {F : X.Modules} (ha : Submodule.span K (a : Set R) = B)
    (hb : Submodule.span K (b : Set R) = A) {inv : ↥b → R} (hi : ∀ x : ↥b, x.val * inv x = 1)
    {V : ↥b → X.Opens} (hV : iSup V = ⊤) (q n : ℕ)
    (data : AffineLayers p F A B b inv V q (n + 1 + q)) :
    LocalPieces p F b (numerator A B) (denominator A B) q (n + 1) := by
  obtain ⟨e, onto, agree⟩ := data
  let d := n + 1 + q
  let l (x : ↥b) := LinearMap.mulLeft K (inv x ^ d)
  let P (x : ↥b) := (affinePower A B (inv x) q).comap (l x)
  let j (x : ↥b) : P x →ₗ[K] affinePower A B (inv x) q :=
    ((l x).comp (P x).subtype).codRestrict _ (fun z => z.property)
  have hj (x : ↥b) : Function.Surjective (j x) := by
    intro r
    have hu : inv x * x.val = 1 := (mul_comm _ _).trans (hi x)
    have h : l x (x.val ^ d * r.val) = r.val := by
      change inv x ^ d * (x.val ^ d * r.val) = r.val
      rw [← mul_assoc, ← mul_pow, hu, one_pow, one_mul]
    have hm : l x (x.val ^ d * r.val) ∈ affinePower A B (inv x) q := by
      rw [h]; exact r.property
    exact ⟨⟨x.val ^ d * r.val, hm⟩, Subtype.ext h⟩
  refine ⟨V, P, fun x => (e x).comp (j x), hV, ?_,
    fun x => (onto x).comp (hj x), ?_⟩
  · intro x z
    have hx : x.val ∈ A := by rw [← hb]; exact Submodule.subset_span x.property
    exact numerator_chart hx (hi x) q (n + 1)
  · intro x y z t
    refine (agree x y (j x z) (j y t)).trans ?_
    rw [denominator_overlap ha hb x.property y.property (hi x)]
    change (∃ k : ℕ, (inv x * y.val) ^ k *
        (inv x ^ d * z.val - (inv x * y.val) ^ d * (inv y ^ d * t.val)) ∈
          affinePower A B (inv x) (q + 1)) ↔ _
    simp only [frame_change (hi y)]
    <;> rfl

/-- A single threshold suffices for all rows, with F allowed to
vary with both indices. -/
theorem affine_comparison [Module.Finite K B] (hBA : B ≤ A)
    (hb : Submodule.span K (b : Set R) = A) {inv : ↥b → R} (hi : ∀ x : ↥b, x.val * inv x = 1)
    {V : ↥b → X.Opens} (hV : iSup V = ⊤) :
    ∃ N, ∀ q n, N ≤ n → ∀ F : X.Modules, AffineLayers p F A B b inv V q (n + 1 + q) →
      Nonempty (piece (A ^ (n + 1) * B ^ q) (A ^ n * B ^ (q + 1)) ≃ₗ[K]
        cohomologyOverField K p F 0) := by
  obtain ⟨a, ha⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite K B)
  have hc : Stable a b (numerator A B) := by
    rw [numerator_eq ha hb]
    exact blocks_stable a b
  have hd := denominator_stable ha hb
  obtain ⟨N, sep, patch⟩ := projective_patching hc hd (numerator_eq ha hb).le
    (denominator_le hBA)
  refine ⟨N, fun q n hn F data => ?_⟩
  exact global_piece p F hd sep patch (Nat.le_succ_of_le hn)
    (local_of_affine p ha hb hi hV q n data)

end QHD.StacksBridge.Noether
