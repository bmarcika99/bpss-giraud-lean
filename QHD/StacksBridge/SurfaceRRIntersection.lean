import QHD.StacksBridge.SurfaceRRDual
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorPowerShortExactIso

/-! # The intersection pairing in surface Riemann–Roch

Apply the rank-two twist formula to an extension of two line bundles.
The determinant comparison (Stacks 0B38) turns additivity in the middle
term into additivity of intersection under tensor product.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.ReflexiveModules (dualSheaf)

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}

abbrev Line (L : X.Modules) :=
  Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L

theorem line_rank {L : X.Modules} (hL : Line L) :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} L 1 :=
  (Stacks.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X L).mp hL

def extensionDetIso (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (h₁ : Line S.X₁) (h₃ : Line S.X₃) : tensor S.X₁ S.X₃ ≅ det S.X₂ := by
  let i := Scheme.Modules.exteriorPowerOneIsoSelf S.X₁
  let j := Scheme.Modules.exteriorPowerOneIsoSelf S.X₃
  let e : tensor (Scheme.Modules.exteriorPower S.X₁ 1)
      (Scheme.Modules.exteriorPower S.X₃ 1) ≅ det S.X₂ :=
    @asIso _ _ _ _ _ (@Stacks.SheafOfModules.TopWedge.isIso_detComparison _ X.sheaf
      S.X₁ S.X₂ S.X₃ (_root_.SheafOfModules.algebras _ S.X₁)
      (_root_.SheafOfModules.algebras _ S.X₂) (_root_.SheafOfModules.algebras _ S.X₃)
      S.f S.g S.zero hS.exact hS.mono_f hS.epi_g 1 0 (line_rank h₁) (line_rank h₃))
  exact Stacks.Tag01VSPullbackTensor.tensorSheafMapIso i.symm j.symm ≪≫ e

variable (p : X ⟶ Spec (.of K)) [IsProper p] {L M N : X.Modules}

include p in
theorem line_coherent (hL : Line L) : L.IsCoherent := by
  letI := line_rank hL
  exact coherent p L 1

theorem intersection_iso_left (hL : L.IsCoherent) (hM : M.IsCoherent)
    (hN : N.IsCoherent) (e : L ≅ M) :
    intersection p L N = intersection p M N := by
  have t := chi_iso p (tensor_coherent hL hN) (tensor_coherent hM hN)
    (Stacks.Tag01VSPullbackTensor.tensorSheafMapIso e (Iso.refl N))
  unfold intersection
  rw [t, chi_iso p hL hM e]

theorem intersection_comm (hL : Line L) (hM : Line M) :
    intersection p L M = intersection p M L := by
  unfold intersection
  rw [chi_comm p (line_coherent p hL) (line_coherent p hM)]
  ring

theorem intersection_unit (hL : Line L) : intersection p (unit X) L = 0 := by
  unfold intersection
  rw [chi_unit_tensor p (line_coherent p hL)]
  ring

variable [AlgebraicGeometry.IsReduced X]

theorem intersection_extension (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (S : ShortComplex X.Modules) (hS : S.ShortExact) (h₁ : Line S.X₁) (h₃ : Line S.X₃)
    (hN : Line N) :
    intersection p (tensor S.X₁ S.X₃) N = intersection p S.X₁ N + intersection p S.X₃ N := by
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} S.X₂ 2 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact S hS 1 1
      (line_rank h₁) (line_rank h₃)
  letI := line_rank hN
  letI := det_rank S.X₂
  have c₁ := line_coherent p h₁
  have c₂ := coherent p S.X₂ 2
  have c₃ := line_coherent p h₃
  rw [intersection_iso_left p (tensor_coherent c₁ c₃) (coherent p (det S.X₂) 1)
    (coherent p N 1) (extensionDetIso S hS h₁ h₃)]
  have t := twist_rr p S.X₂ hd N hN
  rw [chi_tensor_add p N 1 hS c₁ c₂ c₃, chi_add p hS c₁ c₂ c₃] at t
  unfold intersection at t ⊢
  omega

theorem intersection_tensor (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (hL : Line L) (hM : Line M) (hN : Line N) :
    intersection p (tensor L M) N = intersection p L N + intersection p M N :=
  intersection_extension p hd
    (ShortComplex.mk (biprod.inl : L ⟶ L ⊞ M) (biprod.snd : L ⊞ M ⟶ M) (by simp))
    (ShortComplex.Splitting.ofHasBinaryBiproduct L M).shortExact hL hM hN

theorem intersection_dual (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (hL : Line L) (hM : Line M) :
    intersection p (dualSheaf L) M = -intersection p L M := by
  have d := dual_line L hL
  have e := intersection_tensor p hd d hL hM
  rw [intersection_iso_left p (tensor_coherent (line_coherent p d) (line_coherent p hL))
    (unit_coherent p) (line_coherent p hM) (evalIso L hL), intersection_unit p hM] at e
  omega

theorem self_intersection (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (hL : Line L) :
    intersection p L L = chi p L + chi p (dualSheaf L) - 2 * chi p (unit X) := by
  have h := intersection_dual p hd hL hL
  have e := chi_iso p (tensor_coherent (line_coherent p (dual_line L hL))
    (line_coherent p hL)) (unit_coherent p) (evalIso L hL)
  unfold intersection at h ⊢
  rw [e] at h
  omega

end QHD.StacksBridge.SurfaceRR
