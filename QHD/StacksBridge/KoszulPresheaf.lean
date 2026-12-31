import QHD.StacksBridge.KoszulBinary
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerCoherent

/-! # The Koszul differential on sections and the two lowest symmetric powers -/

noncomputable section

open CategoryTheory Opposite Stacks.ChaoticSite PresheafOfModules
open scoped TensorProduct

universe u v

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000

section Algebra

variable {R S M N M' N' : Type u} [CommRing R] [CommRing S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module S M'] [AddCommGroup N'] [Module S N']

theorem tensor_restrict_apply (φ : R →+* S) (a : M →ₛₗ[φ] M') (b : N →ₛₗ[φ] N')
    (z : M ⊗[R] N) :
    ModuleCat.tensorRestrictMap φ a b z = TensorProduct.map a b z := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => exact ModuleCat.tensorRestrictMap_tmul φ a b x y
  | add x y hx hy =>
    exact ((ModuleCat.tensorRestrictMap φ a b).hom.map_add x y).trans
      ((congrArg₂ (· + ·) hx hy).trans ((TensorProduct.map a b).map_add x y).symm)

theorem koszul_naturality (φ : R →+* S) (a : M →ₛₗ[φ] M') (p q : ℕ)
    (z : (⋀[R]^(p + 1) M) ⊗[R] SymPow.symmetricPower q R M) :
    homogeneousKoszulDifferential S M' p q
        (ModuleCat.tensorRestrictMap φ (ExteriorAlgebra.powMapₛₗ (p + 1) φ a)
          (SymPow.symMapₛₗ q φ a) z) =
      ModuleCat.tensorRestrictMap φ (ExteriorAlgebra.powMapₛₗ p φ a)
        (SymPow.symMapₛₗ (q + 1) φ a) (homogeneousKoszulDifferential R M p q z) := by
  rw [tensor_restrict_apply, tensor_restrict_apply]
  exact (restrict_koszul φ a p q z).symm

/-- In degrees zero and one there are no adjacent slots to interchange. -/
theorem low_bijective (k : ℕ) (hk : k ≤ 1) :
    Function.Bijective (TensorAlgebra.symQuot (R := R) (M := M) k) := by
  refine ⟨LinearMap.ker_eq_bot.mp ?_, TensorAlgebra.surjective_symQuot k⟩
  rw [TensorAlgebra.ker_symQuot]
  apply le_bot_iff.mp
  refine iSup_le fun i => ?_
  have hi := i.isLt
  omega

end Algebra

variable {C : Type u} [Category.{v} C] {O : Cᵒᵖ ⥤ CommRingCat.{u}}
  (F : PresheafOfModules.{u} (O ⋙ forget₂ CommRingCat RingCat))

abbrev rawTerm (p q : ℕ) :=
  PresheafOfModules.tensorObj (O := O) (extPow p F) (symPow q F)

def rawApp (p q : ℕ) (V : Cᵒᵖ) :
    (rawTerm F (p + 1) q).obj V →ₗ[(O ⋙ forget₂ _ RingCat).obj V]
      (rawTerm F p (q + 1)).obj V :=
  homogeneousKoszulDifferential ((O ⋙ forget₂ _ RingCat).obj V) (F.obj V) p q

def rawD (p q : ℕ) : rawTerm F (p + 1) q ⟶ rawTerm F p (q + 1) where
  app V := ModuleCat.ofHom (rawApp F p q V)
  naturality {_ _} f := ModuleCat.hom_ext (LinearMap.ext fun t =>
    koszul_naturality ((O ⋙ forget₂ _ RingCat).map f).hom (F.restrictₛₗ f) p q t)

theorem raw_comp (q : ℕ) : rawD F 1 q ≫ rawD F 0 (q + 1) = 0 :=
  PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext (LinearMap.ext fun t =>
    LinearMap.congr_fun
      (homogeneousKoszulDifferential_comp ((O ⋙ forget₂ _ RingCat).obj V) (F.obj V) 0 q) t)

theorem raw_exact (q : ℕ) (V : Cᵒᵖ)
    (b : Module.Basis (Fin 2) ((O ⋙ forget₂ _ RingCat).obj V) (F.obj V)) :
    Function.Injective ((rawD F 1 q).app V) ∧
    Function.Exact ((rawD F 1 q).app V) ((rawD F 0 (q + 1)).app V) ∧
    Function.Surjective ((rawD F 0 (q + 1)).app V) :=
  koszul_binary b q

def lowApp (k : ℕ) (hk : k ≤ 1) (V : Cᵒᵖ) :
    (tensorPow k F).obj V ≃ₗ[(O ⋙ forget₂ _ RingCat).obj V] (symPow k F).obj V :=
  LinearEquiv.ofBijective (symQuotApp F k V)
    (low_bijective (R := (O ⋙ forget₂ _ RingCat).obj V) (M := F.obj V) k hk)

def lowIso (k : ℕ) (hk : k ≤ 1) : tensorPow k F ≅ symPow k F :=
  PresheafOfModules.isoMk (fun V => (lowApp F k hk V).toModuleIso)
    fun {_ _} f => (symQuotHom F k).naturality f

end QHD.StacksBridge.Noether
