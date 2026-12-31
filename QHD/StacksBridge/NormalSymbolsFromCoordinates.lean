import QHD.StacksBridge.SegreLabels
import QHD.StacksBridge.NormalClassMaps
import QHD.StacksBridge.GiraudDiagonal

/-! # The positive normal symbols for the chosen projective coordinates -/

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

variable [Algebra K X.functionField] {p : X ⟶ Spec (.of K)} [IsProper p] [Smooth p]
  {a : ι → X.functionField}

/-- Evaluate all the positive layers in the generic bases of the
symmetric differentials. The symbols themselves are untwisted. -/
theorem normal_symbols_of_generators [Finite ι] (hp : Coefficients (RingHom.id K) p)
    (hs : ChartGenerators p s) (ha : RationalLabels s a)
    (hΩ : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      p.relativeDifferentials 2) :
    NormalSymbols p L (Submodule.span K (Set.range a)) := by
  letI := hΩ
  let U := Submodule.span K (Set.range a)
  obtain ⟨b, j, k, hb, hj, hn, hcov⟩ := segre_labels hs ha
  let A (x : ↥b) : X.affineOpens := ⟨nvCover s (j x), hs.2.1 _⟩
  let B (x : ↥b) : X.affineOpens := ⟨nvCover s (k x), hs.2.1 _⟩
  let D (x : ↥b) := onDiag p (A x) (B x)
  let inv (x : ↥b) := (a (j x))⁻¹ ⊗ₜ[K] (a (k x))⁻¹
  have hA (x : ↥b) : Nonempty (A x).val := (ha.1 _).mp (hn x).1
  have hB (x : ↥b) : Nonempty (B x).val := (ha.1 _).mp (hn x).2
  have hD (x : ↥b) : Nonempty (D x) := by
    letI := hA x
    letI := hB x
    exact onDiag_nonempty p _ _
  have left (x : ↥b) : D x ≤ nvCover s (j x) :=
    (onDiag_eq p (A x) (B x)).le.trans inf_le_left
  have right (x : ↥b) : D x ≤ nvCover s (k x) :=
    (onDiag_eq p (A x) (B x)).le.trans inf_le_right
  refine ⟨b, inv, D, hb, fun x => ?_, ?_, fun q => ?_⟩
  · rw [← hj x]
    exact pair_inverse (hn x).1 (hn x).2
  · refine top_le_iff.mp fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨x, hx⟩ := hcov y
    exact ⟨x, (onDiag_eq p (A x) (B x)).ge hx⟩
  · let F := sym p.relativeDifferentials (q + 1)
    letI := sym_rank p.relativeDifferentials (q + 1)
    letI : F.IsCoherent := SurfaceRR.coherent p F (q + 1 + 1)
    letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
    obtain ⟨v,hv⟩ := bundle_display hp F (q + 1) (sym_rank p.relativeDifferentials _)
    let H (x : ↥b) : Submodule K (genericForms X.functionField (q + 1)) :=
      LinearMap.range (@v (D x) (hD x))
    have symbols (x : ↥b) :
        ∃ σ : diagonalPower U (inv x) (q + 1) →ₗ[K] H x,
          Function.Surjective σ ∧
          (∀ r, σ r = 0 ↔ r.val ∈ diagonalPower U (inv x) (q + 2)) ∧
          ∀ r, ∃ t : ↥(diagIdeal p (rectangle p (A x) (B x)) ^ (q + 1)),
            (letI := hA x; letI := hB x; rectValue (A x) (B x) hp t.val = r.val ∧
              (σ r).val = classValue v (A x) (B x) t) := by
      letI : Nonempty (nvCover s (j x)) := hA x
      letI : Nonempty (nvCover s (k x)) := hB x
      letI := hA x
      letI := hB x
      have gen (i : ι) : a i ∈ U := Submodule.subset_span (Set.mem_range_self i)
      exact symbol_on_chart hp hv (A := A x) (B := B x) (q := q) (i := inv x) (U := U)
        (rect_image (A x) (B x) hp U _ _ (gen _) (gen _) (hn x).1 (hn x).2
          (coordinate_mem hp hs ha (j x)) (coordinate_mem hp hs ha (k x)))
    choose σ onto ker rep using symbols
    refine ⟨H, ⟨σ, onto, ker, ?_⟩, ?_⟩
    · intro x y r t c hc
      letI := hA x
      letI := hB x
      letI := hA y
      letI := hB y
      obtain ⟨z, hz, ez⟩ := rep x r
      obtain ⟨w, hw, ew⟩ := rep y t
      rw [ez, ew]
      exact classValue_transition hp hv (A := A x) (B := B x) (C := A y) (D := B y)
        z w c (by rw [hz, hw, hc])
    · intro d
      have f : WeightedFrames p F D H (fun _ _ => 1) := read_frames hv D hD
      obtain ⟨e, he⟩ := frames_read hD (frames_double ha f j k left right d)
      refine ⟨e, fun x y r t => ?_⟩
      have ew : diagonalMul K X.functionField ((inv x * y.val) ^ d) =
          (((a (k x))⁻¹ * a (k y)) * ((a (j x))⁻¹ * a (j y))) ^ d := by
        rw [← hj y]
        exact pair_weight _ _ _ _ _
      rw [ew]
      exact he x y r t

end QHD.StacksBridge.Noether
