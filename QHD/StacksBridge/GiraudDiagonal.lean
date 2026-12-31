import QHD.StacksBridge.HomogeneousCoordinates
import QHD.StacksBridge.DiagonalSymbols
import QHD.StacksBridge.DiagonalZeroLayer
import QHD.StacksBridge.GiraudKoszul

/-! # The two projective comparisons in the BPSS Noether argument

On the Segre charts only positive normal degrees need differential
forms. Degree zero follows from the ordinary coordinate computation.
The resulting comparisons concern the actual degree-zero cohomology
spaces appearing in GiraudKoszul.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.Ample
open QHD.Deformation.RationalHomology
open scoped TensorProduct

universe u v

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  (L : X.Modules) [IsInvertibleModule X L] {R : Type v} [CommRing R] [Algebra K R]

/-- Affine normal symbols, expressed using the powers of the kernel
of multiplication in the product charts. The symbol has normal degree
q+1. The Segre frame of degree d restricts to a frame of L^(2d). -/
def NormalFrames (U : Submodule K R) : Prop :=
  ∃ (b : Finset (R ⊗[K] R)) (i : ↥b → R ⊗[K] R) (V : ↥b → X.Opens),
    Submodule.span K (b : Set (R ⊗[K] R)) = segre U ∧
    (∀ x : ↥b, x.val * i x = 1) ∧ iSup V = ⊤ ∧
    ∀ q d : ℕ, ChartMaps p (twist L (sym p.relativeDifferentials (q + 1)) (2 * d))
      b i V (fun x => diagonalPower U (i x) (q + 1))
        (fun x => diagonalPower U (i x) (q + 2)) d

/-- The same untwisted affine symbol maps serve for all powers of L.
The linear equivalences below are the local frames for the twists,
with the ordinary change of frame on the diagonal. -/
def NormalSymbols (U : Submodule K R) : Prop :=
  ∃ (b : Finset (R ⊗[K] R)) (i : ↥b → R ⊗[K] R) (V : ↥b → X.Opens),
    Submodule.span K (b : Set (R ⊗[K] R)) = segre U ∧
    (∀ x : ↥b, x.val * i x = 1) ∧ iSup V = ⊤ ∧
    ∀ q : ℕ, ∃ H : ↥b → Submodule K (genericForms R (q + 1)),
      SymbolMaps (fun x => diagonalPower U (i x) (q + 1))
        (fun x => diagonalPower U (i x) (q + 2)) H ∧
      ∀ d : ℕ,
        let F := twist L (sym p.relativeDifferentials (q + 1)) (2 * d)
        ∃ e : ∀ x, H x ≃ₗ[K] localH p F (V x),
          ∀ x y, ∀ r : H x, ∀ s : H y,
            OpenCech.restrict (RingHom.id K) p F (inf_le_left : V x ⊓ V y ≤ V x) (e x r) =
            OpenCech.restrict (RingHom.id K) p F (inf_le_right : V x ⊓ V y ≤ V y) (e y s) ↔
            r.val = diagonalMul K R ((i x * y.val) ^ d) • s.val

theorem normal_frames {U : Submodule K R} (data : NormalSymbols p L U) :
    NormalFrames p L U := by
  obtain ⟨b, i, V, hb, hi, hV, rows⟩ := data
  have hx (x : ↥b) : x.val ∈ segre U := by rw [← hb]; exact Submodule.subset_span x.property
  refine ⟨b, i, V, hb, hi, hV, fun q d => ?_⟩
  obtain ⟨H, ⟨σ, onto, ker, act⟩, twists⟩ := rows q
  obtain ⟨e, he⟩ := twists d
  refine ⟨fun x => (e x).toLinearMap.comp (σ x), fun x => (e x).surjective.comp (onto x), ?_⟩
  intro x y r s
  have hu : x.val * i y * (i x * y.val) = 1 := by
    rw [mul_mul_mul_comm, hi x, mul_comm (i y), hi y, one_mul]
  exact (he x y (σ x r) (σ y s)).trans
    (symbol_overlap σ ker act x y r s _ _ hu
      (symbol_times_ratio (hx x) (hx y) (hi x) r.property)
      (symbol_change_chart (hx x) (hx y) (hi x) (hi y) s.property)
      (fun _ hz => symbol_times_ratio (hx x) (hx y) (hi x) hz) d)

variable {U : Submodule K R}

theorem positive_diagonal_sections [Module.Finite K U] (normal : NormalFrames p L U) :
    ∃ N, ∀ q n : ℕ, N ≤ n →
      Nonempty (diagonalPiece U n (q + 1) ≃ₗ[K]
        sections p L (sym p.relativeDifferentials (q + 1)) (2 * (n + 1 + (q + 1)))) := by
  obtain ⟨b, i, V, hb, hi, hV, frames⟩ := normal
  letI := segre_finite U
  have hB : minors U ≤ segre U := skew_le (flip_stable U)
  letI : Module.Finite K (minors U) := finite_smaller hB
  have h (q : ℕ) : (fun x => affinePower (segre U) (minors U) (i x) q) =
      fun x => diagonalPower U (i x) q := by
    funext x
    have hx : x.val ∈ segre U := by rw [← hb]; exact Submodule.subset_span x.property
    exact normalized_minors hx (hi x) q
  obtain ⟨N, hN⟩ := affine_comparison p hB hb hi hV
  refine ⟨N, fun q n hn => ?_⟩
  apply hN (q + 1) n hn (twist L (sym p.relativeDifferentials (q + 1)) (2 * (n + 1 + (q + 1))))
  unfold AffineLayers
  rw [h, h]
  exact frames q _

def twist_zero_equiv (n : ℕ) :
    sections p L (unit X) n ≃ₗ[K] sections p L (sym p.relativeDifferentials 0) n :=
  let e : twist L (unit X) n ≅ twist L (sym p.relativeDifferentials 0) n :=
    Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X)
      (symZeroIso p.relativeDifferentials).symm (Iso.refl _)
  (overFieldIso p _ 0).toLinearEquiv.trans
    ((fieldEquiv (RingHom.id K) p 0 e).trans (overFieldIso p _ 0).toLinearEquiv.symm)

/-- In particular, even the bound for all the diagonal comparisons
can be chosen independently of q. This does not assert uniform Serre
vanishing for the symmetric powers. -/
theorem diagonal_sections (coords : CoordinateFrames p L U) (normal : NormalFrames p L U) :
    ∃ N, ∀ q n : ℕ, N ≤ n →
      Nonempty (diagonalPiece U n q ≃ₗ[K]
        sections p L (sym p.relativeDifferentials q) (2 * (n + 1 + q))) := by
  letI := coordinate_finite p L coords
  obtain ⟨A, hA⟩ := homogeneous_sections p L coords
  obtain ⟨B, hB⟩ := diagonal_zero U
  obtain ⟨C, hC⟩ := positive_diagonal_sections p L normal
  refine ⟨max A (max B C), fun q n hn => ?_⟩
  cases q with
  | zero =>
    obtain ⟨e⟩ := hB n (by omega)
    obtain ⟨f⟩ := hA (2 * (n + 1)) (by omega)
    exact ⟨(e.trans f).trans (twist_zero_equiv p L (2 * (n + 1)))⟩
  | succ q => exact hC q n (by omega)

variable [CharZero K] [IsProper p] [Smooth p] [IsIntegral X]

theorem noether_of_charts (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (coords : CoordinateFrames p L U) (normal : NormalSymbols p L U) :
    linearEuler p L + intersection p L (canonicalTwo p) = 0 ∧
      canonicalSquare p + hodgeEuler p = 12 * surfaceEuler p (structureModule X) +
        2 * canonicalEulerDefect p := by
  letI := coordinate_finite p L coords
  obtain ⟨N, hN⟩ := diagonal_sections p L coords (normal_frames p L normal)
  exact noether_of_sections p L U eqd hd hL (homogeneous_sections p L coords)
    (fun q => ⟨N, hN q⟩)

theorem tangent_bpss_of_charts (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (hL : Stacks.Ample.IsAmple X L)
    (coords : CoordinateFrames p L U) (normal : NormalSymbols p L U)
    {R' : Type v} [CommRing R'] [Algebra K R'] {U' : Submodule K R'}
    [IsInvertibleModule X (tensor L (canonicalTwo p))]
    (hL' : Stacks.Ample.IsAmple X (tensor L (canonicalTwo p)))
    (coords' : CoordinateFrames p (tensor L (canonicalTwo p)) U')
    (normal' : NormalSymbols p (tensor L (canonicalTwo p)) U')
    (V : TopCat.{0}) (comparison : hodgeEuler p = euler4 V) :
    surfaceEuler p (tangentSheaf p) =
      14 * surfaceEuler p (structureModule X) - 2 * euler4 V := by
  have hA : Line L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).mpr
      (inferInstance : IsInvertibleModule X L)
  have h1 := noether_of_charts p L eqd hd hL coords normal
  have h2 := noether_of_charts p (tensor L (canonicalTwo p)) eqd hd hL' coords' normal'
  have hc := canonical_defect_of_slopes p eqd hd L hA h1.1 h2.1
  have hn := h1.2
  rw [hc, mul_zero, add_zero] at hn
  exact tangent_bpss_of_noether p eqd hd V hc hn comparison

end QHD.StacksBridge.Noether
