import QHD.StacksBridge.NoetherRank
import QHD.StacksBridge.NoetherDifferences

/-! # Euler characteristics of the symmetric cotangent powers

Only the rank, the first two powers, and the rank-two Koszul sequences
are used. In particular no Euler characteristic is specified as part
of the sequence. We first allow an arbitrary line twist M.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}

def KoszulPowers (E : X.Modules) (S : ℕ → X.Modules) : Prop :=
  (∀ q, AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (S q) (q + 1)) ∧
  Nonempty (S 0 ≅ unit X) ∧ Nonempty (S 1 ≅ E) ∧
  ∀ q, ∃ f : tensor (S q) (det E) ⟶ tensor (S (q + 1)) E,
    ∃ g : tensor (S (q + 1)) E ⟶ S (q + 2), ∃ w : f ≫ g = 0,
      (ShortComplex.mk f g w).ShortExact

/-- With e = χ(M), d = M.K + δ, k = K², h = χ of the Hodge complex. -/
def symIndex (e d k h q : ℤ) : ℤ :=
  6 * (q + 1) * e + 3 * q * (q + 1) * d +
    q * (q + 1) * (q - 1) * k - q * (q + 1) * (q + 2) * h

theorem symIndex_step (e d k h q : ℤ) :
    symIndex e d k h (q + 1) + symIndex (e + d) (k + d) k h (q + 1) -
      6 * ((q + 2) * h) - symIndex (e + d) (k + d) k h q =
        symIndex e d k h (q + 2) := by
  unfold symIndex
  ring

variable (p : X ⟶ Spec (.of K)) [IsProper p] [Smooth p] [IsIntegral X]

theorem canonical_shift (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (M : X.Modules) (hM : Line M) :
    chi p (tensor (canonicalTwo p) M) =
      chi p M + intersection p M (canonicalTwo p) + canonicalEulerDefect p := by
  letI := cotangent_rank p eqd hd
  have hk : Line (canonicalTwo p) := det_line p.relativeDifferentials
  rw [intersection_comm p hM hk]
  unfold intersection canonicalEulerDefect
  ring

set_option maxHeartbeats 12000000 in
theorem koszul_step (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {S : ℕ → X.Modules} (hs : KoszulPowers p.relativeDifferentials S)
    (q : ℕ) (M : X.Modules) (hM : Line M) :
    chi p (tensor (S (q + 2)) M) = chi p (tensor (S (q + 1)) M) +
      chi p (tensor (S (q + 1)) (tensor (canonicalTwo p) M)) -
      ((q : ℤ) + 2) * hodgeEuler p - chi p (tensor (S q) (tensor (canonicalTwo p) M)) := by
  letI := cotangent_rank p eqd hd
  letI := line_rank hM
  letI := hs.1 q
  letI := hs.1 (q + 1)
  letI := hs.1 (q + 2)
  have cq := coherent p (S q) (q + 1)
  have ck : (canonicalTwo p).IsCoherent := line_coherent p (det_line p.relativeDifferentials)
  have ce := coherent p p.relativeDifferentials 2
  obtain ⟨f, g, w, hw⟩ := hs.2.2.2 q
  have t : chi p (tensor (tensor (S (q + 1)) p.relativeDifferentials) M) =
      chi p (tensor (tensor (S q) (canonicalTwo p)) M) + chi p (tensor (S (q + 2)) M) :=
    @chi_tensor_add K _ X p _ M 1 (line_rank hM) (ShortComplex.mk f g w) hw
      (tensor_coherent cq ck)
      (tensor_coherent (coherent p (S (q + 1)) (q + 1 + 1)) ce)
      (coherent p (S (q + 2)) (q + 2 + 1))
  rw [cotangent_twist p eqd hd (S (q + 1)) (q + 1 + 1) M hM,
    chi_join p cq ck (line_coherent p hM),
    show ((q + 1 + 1 : ℕ) : ℤ) = (q : ℤ) + 2 by omega] at t
  omega

theorem symmetric_rr (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {S : ℕ → X.Modules} (hs : KoszulPowers p.relativeDifferentials S)
    (q : ℕ) (M : X.Modules) (hM : Line M) :
    6 * chi p (tensor (S q) M) = symIndex (chi p M) (intersection p M (canonicalTwo p) + canonicalEulerDefect p)
      (canonicalSquare p) (hodgeEuler p) q := by
  letI := cotangent_rank p eqd hd
  have hk : Line (canonicalTwo p) := det_line p.relativeDifferentials
  induction q using Nat.twoStepInduction generalizing M with
  | zero =>
    letI := hs.1 0
    have e := chi_iso p
      (tensor_coherent (coherent p (S 0) 1) (line_coherent p hM))
      (tensor_coherent (unit_coherent p) (line_coherent p hM))
      (Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (Classical.choice hs.2.1) (Iso.refl M))
    rw [e, chi_unit_tensor p (line_coherent p hM), Nat.cast_zero]
    unfold symIndex
    ring
  | one =>
    letI := hs.1 1
    letI := line_rank (unit_line X)
    have cm := line_coherent p hM
    have e := chi_iso p (tensor_coherent (coherent p (S 1) 2) cm)
      (tensor_coherent (coherent p p.relativeDifferentials 2) cm)
      (Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (Classical.choice hs.2.2.1) (Iso.refl M))
    have t := cotangent_twist p eqd hd (unit X) 1 M hM
    rw [chi_join p (unit_coherent p) (coherent p p.relativeDifferentials 2) cm,
      chi_unit_tensor p (tensor_coherent (coherent p p.relativeDifferentials 2) cm),
      chi_unit_tensor p cm, chi_unit_tensor p (tensor_coherent (line_coherent p hk) cm),
      canonical_shift p eqd hd M hM] at t
    rw [e, t, Nat.cast_one]
    unfold symIndex
    ring
  | more q ih ih' =>
    have hkm := tensor_line hk hM
    rw [koszul_step p eqd hd hs q M hM, mul_sub, mul_sub, mul_add,
      ih' M hM, ih' _ hkm, ih _ hkm, canonical_shift p eqd hd M hM,
      intersection_tensor p hd.le hk hM hk]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc]
    simpa only [canonicalSquare, add_assoc] using
      (symIndex_step (chi p M) (intersection p M (canonicalTwo p) + canonicalEulerDefect p)
        (canonicalSquare p) (hodgeEuler p) (q : ℤ))

end QHD.StacksBridge.Noether
