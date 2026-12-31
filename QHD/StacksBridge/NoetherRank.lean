import QHD.StacksBridge.GiraudRiemannRoch
import StacksFrontier.AlgebraicGeometry.CoherentDevissage.IntegralGenericWitness
import StacksFrontier.AlgebraicGeometry.CurveTensorEulerUnit.Devissage

/-! # The surface Euler difference depends only on generic rank

On an integral surface, dévissage at the generic point extends the
vanishing on sheaves supported in dimension at most one to a formula
for all coherent sheaves. We will apply it to twisted symmetric powers.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) [IsProper p]

theorem chi_rotate {F G H : X.Modules}
    (hf : F.IsCoherent) (hg : G.IsCoherent) (hh : H.IsCoherent) :
    chi p (tensor (tensor F G) H) = chi p (tensor (tensor H F) G) := by
  rw [chi_comm p (tensor_coherent hf hg) hh]
  exact chi_iso p (tensor_coherent hh (tensor_coherent hf hg))
    (tensor_coherent (tensor_coherent hh hf) hg)
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      X.ringCatIsSheaf H F G).symm

theorem chi_join {F G H : X.Modules}
    (hf : F.IsCoherent) (hg : G.IsCoherent) (hh : H.IsCoherent) :
    chi p (tensor (tensor F G) H) = chi p (tensor F (tensor G H)) :=
  chi_iso p (tensor_coherent (tensor_coherent hf hg) hh)
    (tensor_coherent hf (tensor_coherent hg hh))
    (Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf
      X.ringCatIsSheaf F G H)

theorem tensor_line {L M : X.Modules} (hL : Line L) (hM : Line M) : Line (tensor L M) := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L := hL
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf M := hM
  exact Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatIsSheaf L M

variable [IsIntegral X]

/-- The linear coefficient of twice the Euler polynomial is additive. -/
theorem linearEuler_tensor (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    {A B : X.Modules} (hA : Line A) (hB : Line B) :
    linearEuler p (tensor A B) = linearEuler p A + linearEuler p B := by
  have hAB := tensor_line hA hB
  have e := intersection_tensor p hd hA hB hAB
  rw [intersection_comm p hA hAB, intersection_tensor p hd hA hB hA,
    intersection_comm p hB hAB, intersection_tensor p hd hA hB hB,
    intersection_comm p hB hA] at e
  unfold linearEuler
  unfold intersection at e ⊢
  omega

/-- Compare the linear coefficients for L and L tensored by the canonical
line. The two diagonal calculations force the canonical Euler defect to zero. -/
theorem canonical_defect_of_slopes [Smooth p]
    (eqd : TopologicalSpace.Equidimensional X)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (A : X.Modules) (hA : Line A)
    (h1 : linearEuler p A + intersection p A (canonicalTwo p) = 0)
    (h2 : linearEuler p (tensor A (canonicalTwo p)) +
      intersection p (tensor A (canonicalTwo p)) (canonicalTwo p) = 0) :
    canonicalEulerDefect p = 0 := by
  letI := cotangent_rank p eqd hd
  have hk : Line (canonicalTwo p) := det_line p.relativeDifferentials
  rw [linearEuler_tensor p hd.le hA hk, intersection_tensor p hd.le hA hk hk] at h2
  unfold linearEuler at h2
  unfold linearEuler at h1
  unfold canonicalEulerDefect
  omega

theorem defect_rank (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]
    (F : X.Modules) (hF : F.IsCoherent) :
    defect p E F = (Scheme.Modules.fiberRank F (genericPoint X) : ℤ) * defect p E (unit X) := by
  letI : IsNoetherian X :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K p
  let P (G : X.Modules) := G.IsCoherent →
    defect p E G = (Scheme.Modules.fiberRank G (genericPoint X) : ℤ) * defect p E (unit X)
  refine Stacks.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_isIntegral
    X P ?_ ?_ ?_ F hF hF
  · intro S hS h₁ h₂ h₃
    have e := defect_add p E hS h₁ h₂ h₃
    have hr := @Scheme.Modules.fiberRank_genericPoint_add_of_shortExact X _ S hS h₁ h₂ h₃
    dsimp only [P]
    rw [hr, Nat.cast_add, add_mul, e]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨u, v⟩ _
      have := u h₁
      have := v h₂
      omega
    · rintro ⟨u, v⟩ _
      rw [u h₁, v h₃]
    · rintro ⟨u, v⟩ _
      have := u h₂
      have := v h₃
      omega
  · intro G Z hZ hn hsub hG
    have hx : genericPoint X ∉ Z := notMem_of_isClosed_of_ne_univ Z hZ hn
    have hnd : IsNowhereDense Z := by
      rw [IsNowhereDense, hZ.closure_eq, interior_eq_empty_iff_dense_compl]
      exact hZ.isOpen_compl.dense ⟨genericPoint X, hx⟩
    have hz : topologicalKrullDim Z ≤ 1 := by
      simpa only [Nat.cast_one] using hnd.topologicalKrullDim_le_of_le_natCast_succ hZ 1 hd
    have r := Scheme.Modules.fiberRank_eq_zero_of_notMem_supp G (genericPoint X)
      (fun h => hx (hsub h))
    rw [r, Nat.cast_zero, zero_mul]
    exact defect_of_dim_support_le_one p E G hG ((topologicalKrullDim_le_of_subset hsub).trans hz)
  · intro _
    letI := line_rank (unit_line X)
    rw [Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank (unit X) 1,
      Nat.cast_one, one_mul]

theorem cotangent_twist (eqd : TopologicalSpace.Equidimensional X) [Smooth p]
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    (F : X.Modules) (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} F r]
    (M : X.Modules) (hM : Line M) :
    chi p (tensor (tensor F p.relativeDifferentials) M) =
      chi p (tensor F M) + chi p (tensor F (tensor (canonicalTwo p) M)) -
        (r : ℤ) * hodgeEuler p := by
  letI := cotangent_rank p eqd hd
  letI := line_rank hM
  have hTensor : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (tensor M F) (1 * r) :=
    AlgebraicGeometry.SheafOfModules.isFiniteLocallyFreeOfRank_tensorSheaf X M F 1 r
  have cf := coherent p F r
  have cm := line_coherent p hM
  have ce := coherent p p.relativeDifferentials 2
  have ck : (canonicalTwo p).IsCoherent := line_coherent p (det_line p.relativeDifferentials)
  have e := defect_rank p hd.le p.relativeDifferentials (tensor M F) (tensor_coherent cm cf)
  have hr : Scheme.Modules.fiberRank (tensor M F) (genericPoint X) = 1 * r :=
    @Scheme.Modules.fiberRank_eq_rank_of_isFiniteLocallyFreeOfRank X (tensor M F)
      (1 * r) hTensor (genericPoint X)
  rw [hr, one_mul, defect_unit] at e
  have h : chi p p.relativeDifferentials - chi p (unit X) - chi p (det p.relativeDifferentials) =
      -hodgeEuler p := by
    unfold hodgeEuler
    simp only [surface_chi p hd.le]
    change _ = -(chi p (unit X) - chi p p.relativeDifferentials + chi p (det p.relativeDifferentials))
    ring
  rw [h, mul_neg] at e
  unfold defect at e
  rw [chi_rotate p cf ce cm, ← chi_join p cf ck cm, chi_rotate p cf ck cm,
    chi_comm p cf cm]
  change chi p (tensor (tensor M F) p.relativeDifferentials) = chi p (tensor M F) +
    chi p (tensor (tensor M F) (det p.relativeDifferentials)) - _
  omega

end QHD.StacksBridge.Noether
