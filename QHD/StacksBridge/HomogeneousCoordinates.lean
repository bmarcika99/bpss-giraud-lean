import QHD.StacksBridge.StandardOpenComparison

/-! # The eventual homogeneous coordinate ring comparison

Use a finite system of rational homogeneous coordinates for the
polarization. On D₊(x) the coordinate algebra is K[U/x], and the
frame for the d-th twist changes by (y/x)^d. No generation of the
section ring in degree one is assumed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.Ample

universe u v

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 280000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  (L : X.Modules) [IsInvertibleModule X L] {R : Type v} [CommRing R] [Algebra K R]

/-- Ordinary coordinates and the transition functions of the powers
of L on the standard opens of the embedding. -/
def CoordinateFrames (U : Submodule K R) : Prop :=
  ∃ (b : Finset R) (i : ↥b → R) (V : ↥b → X.Opens),
    Submodule.span K (b : Set R) = U ∧ (∀ x : ↥b, x.val * i x = 1) ∧ iSup V = ⊤ ∧
    ∀ d : ℕ, ∃ e : ∀ x, (coordinateAlgebra U (i x)).toSubmodule ≃ₗ[K]
        localH p (twist L (unit X) d) (V x),
      ∀ x y, ∀ r : (coordinateAlgebra U (i x)).toSubmodule,
        ∀ s : (coordinateAlgebra U (i y)).toSubmodule,
        OpenCech.restrict (RingHom.id K) p (twist L (unit X) d)
          (inf_le_left : V x ⊓ V y ≤ V x) (e x r) =
          OpenCech.restrict (RingHom.id K) p (twist L (unit X) d)
          (inf_le_right : V x ⊓ V y ≤ V y) (e y s) ↔
        r.val = (i x * y.val) ^ d * s.val

theorem clear_unit {x y i j r t : R} (hx : x * i = 1) (hy : y * j = 1) :
    r = t ↔ ∃ k : ℕ, (i * y) ^ k * (r - t) ∈ (⊥ : Submodule K R) := by
  constructor
  · intro h
    exact ⟨0, by rw [h, sub_self, mul_zero]; exact Submodule.zero_mem _⟩
  · rintro ⟨k, hk⟩
    have h : x * j * (i * y) = 1 := by
      rw [mul_mul_mul_comm, hx, mul_comm j y, hy, one_mul]
    have e := congrArg (fun z => (x * j) ^ k * z) ((Submodule.mem_bot K).mp hk)
    change (x * j) ^ k * ((i * y) ^ k * (r - t)) = (x * j) ^ k * 0 at e
    rw [← mul_assoc, ← mul_pow, h, one_pow, one_mul, mul_zero] at e
    exact sub_eq_zero.mp e

def quotient_zero (A : Submodule K R) : A ≃ₗ[K] piece A ⊥ := by
  have he : (⊥ : Submodule K R).comap A.subtype = ⊥ := by
    ext z
    change z.val ∈ (⊥ : Submodule K R) ↔ z ∈ (⊥ : Submodule K A)
    rw [Submodule.mem_bot, Submodule.mem_bot]
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  exact (Submodule.quotEquivOfEqBot _ he).symm

theorem coordinate_finite {U : Submodule K R} (data : CoordinateFrames p L U) :
    Module.Finite K U := by
  obtain ⟨b, _, _, hb, _⟩ := data
  rw [← hb]
  exact Module.Finite.span_of_finite K b.finite_toSet

theorem homogeneous_sections {U : Submodule K R} (data : CoordinateFrames p L U) :
    ∃ N, ∀ n : ℕ, N ≤ n →
      Nonempty ((U ^ n : Submodule K R) ≃ₗ[K] sections p L (unit X) n) := by
  obtain ⟨b, i, V, hb, hi, hV, frames⟩ := data
  have h (d : ℕ) : AffineLayers p (twist L (unit X) d) U ⊥ b i V 0 d := by
    obtain ⟨e, he⟩ := frames d
    unfold AffineLayers
    have hzero : (fun x => affinePower U (⊥ : Submodule K R) (i x) 0) =
        (fun x => (coordinateAlgebra U (i x)).toSubmodule) := funext fun _ => affine_zero _ _ _
    have hone : (fun x => affinePower U (⊥ : Submodule K R) (i x) (0 + 1)) =
        (fun _ : ↥b => (⊥ : Submodule K R)) := by
      funext x
      simp only [affinePower, zero_add, pow_one, scaleSpace, Submodule.map_bot, Submodule.mul_bot]
    rw [hzero, hone]
    exact ⟨fun x => (e x).toLinearMap, fun x => (e x).surjective,
      fun x y r s => (he x y r s).trans (clear_unit (K := K) (hi x) (hi y))⟩
  obtain ⟨N, hN⟩ := affine_comparison p (B := ⊥) bot_le hb hi hV
  refine ⟨N + 1, fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n =>
    have t := hN 0 n (by omega) _ (h (n + 1))
    have hC : U ^ (n + 1) * (⊥ : Submodule K R) ^ 0 = U ^ (n + 1) := by
      rw [pow_zero, mul_one]
    have hD : U ^ n * (⊥ : Submodule K R) ^ (0 + 1) = (⊥ : Submodule K R) := by
      rw [zero_add, pow_one, Submodule.mul_bot]
    have hker :
        (U ^ n * (⊥ : Submodule K R) ^ (0 + 1)).comap
          (U ^ (n + 1) * (⊥ : Submodule K R) ^ 0).subtype = ⊥ := by
      rw [hD]
      ext z
      change z.val ∈ (⊥ : Submodule K R) ↔ z ∈
        (⊥ : Submodule K (U ^ (n + 1) * (⊥ : Submodule K R) ^ 0))
      rw [Submodule.mem_bot, Submodule.mem_bot]
      exact ⟨fun hz => Subtype.ext hz, fun hz => congrArg Subtype.val hz⟩
    have e₀ :
        piece (U ^ (n + 1) * (⊥ : Submodule K R) ^ 0)
          (U ^ n * (⊥ : Submodule K R) ^ (0 + 1)) ≃ₗ[K]
        U ^ (n + 1) * (⊥ : Submodule K R) ^ 0 :=
      Submodule.quotEquivOfEqBot _ hker
    have eC :
        ↥(U ^ (n + 1) * (⊥ : Submodule K R) ^ 0 : Submodule K R) ≃ₗ[K]
          ↥(U ^ (n + 1) : Submodule K R) :=
      LinearEquiv.ofEq _ _ hC
    have e :
        piece (U ^ (n + 1) * (⊥ : Submodule K R) ^ 0)
            (U ^ n * (⊥ : Submodule K R) ^ (0 + 1)) ≃ₗ[K]
          piece (U ^ (n + 1)) ⊥ :=
      e₀.trans (eC.trans (quotient_zero (U ^ (n + 1))))
    have t' : Nonempty (piece (U ^ (n + 1)) ⊥ ≃ₗ[K]
        cohomologyOverField K p (twist L (unit X) (n + 1)) 0) := by
      obtain ⟨f⟩ := t
      exact ⟨e.symm.trans f⟩
    obtain ⟨e⟩ := t'
    exact ⟨(quotient_zero (U ^ (n + 1))).trans e⟩

end QHD.StacksBridge.Noether
