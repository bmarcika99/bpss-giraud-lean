import QHD.StacksBridge.NoetherSymmetric
import StacksFrontier.AlgebraicGeometry.ProperAmpleCohomology.Basic

/-! # The two section polynomials in the diagonal argument

Use the Stacks tensor powers of the polarization. Serre vanishing
is used separately for each coherent sheaf. There is no uniform
vanishing assumption for the infinitely many symmetric powers.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Ample

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) [IsProper p] (L : X.Modules) [IsInvertibleModule X L]

abbrev twist (F : X.Modules) (n : ℕ) := tensor F (tensorPowModule X L (n : ℤ))

abbrev sections (F : X.Modules) (n : ℕ) := cohomologyOverField K p (twist L F n) 0

theorem eventual_sections (hL : Stacks.Ample.IsAmple X L)
    (F : X.Modules) (hF : F.IsCoherent) :
    ∃ N, ∀ n : ℕ, N ≤ n → (Module.finrank K (sections p L F n) : ℤ) =
      chi p (twist L F n) := by
  letI := hF
  obtain ⟨N, hN⟩ :=
    Stacks.AlgebraicGeometry.ProperAmpleCohomology.exists_isZero_Hgroup_tensorPowTwist p F L hL
  refine ⟨N, fun n hn => ?_⟩
  let a : ℕ → ℤ := fun i =>
    (-1 : ℤ)^i * (Module.finrank K (cohomologyOverField K p (twist L F n) i) : ℤ)
  have hs : Function.support a ⊆ (↑(Finset.range 1) : Set ℕ) := by
    intro i hi
    change i ∈ Finset.range 1
    rw [Finset.mem_range]
    by_contra h
    have hz := isZero_cohomologyOverField_of_isZero_Hgroup K p (twist L F n) i
      (hN n i hn (by omega))
    letI : Subsingleton (cohomologyOverField K p (twist L F n) i) :=
      ModuleCat.subsingleton_of_isZero hz
    have hzero : Module.finrank K (cohomologyOverField K p (twist L F n) i) = 0 :=
      Module.finrank_zero_of_subsingleton
    exact hi (by simp [a, hzero])
  change _ = ∑ᶠ i, a i
  rw [finsum_eq_sum_of_support_subset a hs]
  simp [a, sections]

theorem power_line (n : ℕ) : Line (tensorPowModule X L (n : ℤ)) :=
  (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf
    (tensorPowModule X L (n : ℤ))).mpr (Stacks.Ample.isInvertibleModule_tensorPowModule X L _)

variable [IsIntegral X]

theorem power_intersection (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (M : X.Modules) (hM : Line M) (n : ℕ) :
    intersection p (tensorPowModule X L (n : ℤ)) M = (n : ℤ) * intersection p L M := by
  have hL : Line L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).mpr
      (inferInstance : IsInvertibleModule X L)
  have cm := line_coherent p hM
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact (intersection_iso_left p (line_coherent p (power_line L 0))
      (unit_coherent p) cm (tensorPowModuleZeroIso X L)).trans (intersection_unit p hM)
  | succ n ih =>
    let T := tensorPowModule X L (n : ℤ)
    have e : tensorPowModule X L ((n + 1 : ℕ) : ℤ) ≅ tensor T L :=
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X L
        (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by rw [Nat.cast_add, Nat.cast_one]) ≪≫
        (tensorPowModuleAddIso X L (n : ℤ) 1).symm ≪≫
        Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl T) (tensorPowModuleOneIso X L)
    rw [intersection_iso_left p (line_coherent p (power_line L (n + 1)))
      (line_coherent p (tensor_line (power_line L n) hL)) cm e,
      intersection_tensor p hd (power_line L n) hL hM, ih, Nat.cast_succ]
    ring

variable [Smooth p]

/-- The quadratic coefficient comes from the intersection pairing; the
linear coefficient is kept independent of the canonical class. -/
theorem line_polynomial (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞)) (n : ℕ) :
    2 * chi p (tensorPowModule X L (n : ℤ)) = 2 * surfaceEuler p (structureModule X) +
      (n : ℤ)^2 * intersection p L L + n * linearEuler p L := by
  have hL : Line L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry X.presheaf X.ringCatIsSheaf L).mpr
      (inferInstance : IsInvertibleModule X L)
  rw [surface_chi p hd.le (structureModule X)]
  change _ = 2 * chi p (unit X) + _ + _
  induction n with
  | zero =>
    rw [chi_iso p (line_coherent p (power_line L 0)) (unit_coherent p)
      (tensorPowModuleZeroIso X L), Nat.cast_zero]
    ring
  | succ n ih =>
    let T := tensorPowModule X L (n : ℤ)
    have e : tensorPowModule X L ((n + 1 : ℕ) : ℤ) ≅ tensor T L :=
      Stacks.RelativeVeryAmple.tensorPowModuleCongr X L
        (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by rw [Nat.cast_add, Nat.cast_one]) ≪≫
        (tensorPowModuleAddIso X L (n : ℤ) 1).symm ≪≫
        Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl T) (tensorPowModuleOneIso X L)
    have t : chi p (tensor T L) = chi p T + chi p L - chi p (unit X) +
        intersection p T L := by unfold intersection; ring
    rw [chi_iso p (line_coherent p (power_line L (n + 1)))
      (line_coherent p (tensor_line (power_line L n) hL)) e, t,
      power_intersection p L hd.le L hL n, Nat.cast_succ]
    change 2 * (chi p (tensorPowModule X L (n : ℤ)) + chi p L - chi p (unit X) +
      (n : ℤ) * intersection p L L) = _
    rw [show 2 * (chi p (tensorPowModule X L (n : ℤ)) + chi p L - chi p (unit X) +
      (n : ℤ) * intersection p L L) = 2 * chi p (tensorPowModule X L (n : ℤ)) +
        2 * (chi p L - chi p (unit X) + (n : ℤ) * intersection p L L) by ring, ih]
    unfold linearEuler
    ring

theorem layer_polynomial (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {S : ℕ → X.Modules} (hs : KoszulPowers p.relativeDifferentials S) (n q : ℕ) :
    6 * chi p (twist L (S q) (2 * n)) =
      generalRow (surfaceEuler p (structureModule X)) (canonicalSquare p) (hodgeEuler p)
        (intersection p L L) (intersection p L (canonicalTwo p))
        (linearEuler p L + intersection p L (canonicalTwo p)) (canonicalEulerDefect p) n q := by
  letI := cotangent_rank p eqd hd
  have hk : Line (canonicalTwo p) := det_line p.relativeDifferentials
  let M := tensorPowModule X L ((2 * n : ℕ) : ℤ)
  have e : chi p M = surfaceEuler p (structureModule X) + 2 * (n : ℤ)^2 * intersection p L L +
      n * linearEuler p L := by
    have t := line_polynomial p L eqd hd (2 * n)
    change 2 * chi p M = _ at t
    rw [Nat.cast_mul, Nat.cast_ofNat] at t
    apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
    rw [t]
    ring
  change 6 * chi p (tensor (S q) M) = _
  rw [symmetric_rr p eqd hd hs q M (power_line L (2 * n)), e,
    power_intersection p L hd.le _ hk (2 * n), Nat.cast_mul, Nat.cast_ofNat]
  unfold symIndex generalRow row
  ring

end QHD.StacksBridge.Noether
