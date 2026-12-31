import StacksFrontier.CategoryTheory.Sites.Cohomology.ChaoticSite.SymmetricPowerVanishing.HomogeneousKoszulComplex
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricPowerSheafification
import StacksFrontier.LinearAlgebra.TensorAlgebra.SemilinearMap

/-! # The binary homogeneous Koszul complex

We use the Stacks homogeneous differential, in exterior degrees two,
one and zero. The first map is injective even in symmetric degree zero.
For this use exactness in the whole symmetric algebra, then project
back to the given degree. Restriction of sections changes the base
ring, so we also check naturality under semilinear maps.
-/

noncomputable section

open scoped TensorProduct
open Stacks.ChaoticSite

namespace QHD.StacksBridge.Noether

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 250000

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

theorem koszul_left (b : Module.Basis (Fin 2) R M) (q : ℕ) :
    Function.Injective (homogeneousKoszulDifferential R M 1 q) := by
  letI : Module.Free R M := Module.Free.of_basis b
  letI : Module.Finite R M := Module.Finite.of_basis b
  letI : Subsingleton (⋀[R]^3 M) :=
    exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := R) b b.span_eq 3 (by simp)
  let i := TensorProduct.map (LinearMap.id : (⋀[R]^2 M) →ₗ[R] ⋀[R]^2 M)
    (SymPow.symmetricPower q R M).subtype
  have hi : Function.Injective i := by
    let r := TensorProduct.map (LinearMap.id : (⋀[R]^2 M) →ₗ[R] ⋀[R]^2 M)
      (symmetricPowerProjection R M q)
    have h : r.comp i = LinearMap.id := by
      unfold r i
      rw [← TensorProduct.map_comp, symmetricPowerProjection_subtype,
        LinearMap.id_comp, TensorProduct.map_id]
    exact Function.LeftInverse.injective (show Function.LeftInverse r i from
      fun t => LinearMap.congr_fun h t)
  apply (injective_iff_map_eq_zero _).mpr
  intro t ht
  have he : symmetricKoszulDifferential R M 1 (i t) = 0 := by
    unfold i
    rw [← LinearMap.comp_apply, ← symmetricKoszulDifferential_subtype,
      LinearMap.comp_apply, ht, map_zero]
  obtain ⟨y, hy⟩ := (symmetricKoszul_exact_of_finite_free R M 1 _).mp he
  have hy0 : y = 0 := Subsingleton.elim _ _
  rw [hy0, map_zero] at hy
  exact hi (hy.symm.trans (map_zero i).symm)

theorem koszul_binary (b : Module.Basis (Fin 2) R M) (q : ℕ) :
    Function.Injective (homogeneousKoszulDifferential R M 1 q) ∧
    Function.Exact (homogeneousKoszulDifferential R M 1 q)
      (homogeneousKoszulDifferential R M 0 (q + 1)) ∧
    Function.Surjective (homogeneousKoszulDifferential R M 0 (q + 1)) := by
  letI : Module.Free R M := Module.Free.of_basis b
  letI : Module.Finite R M := Module.Finite.of_basis b
  exact ⟨koszul_left b q,
    homogeneousKoszul_exact_of_symmetricKoszul_exact R M 0 q
      (symmetricKoszul_exact_of_finite_free R M 0),
    homogeneousKoszulDifferential_zero_surjective R M (q + 1)⟩

variable {T : Type*} [CommRing T] {N : Type*} [AddCommGroup N] [Module T N]
  (φ : R →+* T) (u : M →ₛₗ[φ] N)

/-- Compatibility of multiplication by a degree-one element with restriction. -/
theorem restrict_sym_mul (q : ℕ) (x : M) (s : SymPow.symmetricPower q R M) :
    SymPow.symMapₛₗ (q + 1) φ u
      (SymPow.symMulMapBil q (LinearMap.id : M →ₗ[R] M) x s) =
      SymPow.symMulMapBil q (LinearMap.id : N →ₗ[T] N) (u x) (SymPow.symMapₛₗ q φ u s) := by
  apply Subtype.ext
  rw [SymPow.symMapₛₗ_coe]
  change SymmetricAlgebra.mapₛₗ φ u (SymmetricAlgebra.ι R M x * s.val) =
    SymmetricAlgebra.ι T N (u x) * (SymPow.symMapₛₗ q φ u s).val
  rw [map_mul, SymmetricAlgebra.mapₛₗ_ι, SymPow.symMapₛₗ_coe]

theorem restrict_koszul_wedge (p q : ℕ) (v : Fin (p + 1) → M)
    (s : SymPow.symmetricPower q R M) :
    TensorProduct.map (ExteriorAlgebra.powMapₛₗ p φ u) (SymPow.symMapₛₗ (q + 1) φ u)
        (homogeneousKoszulDifferential R M p q
          (exteriorPower.ιMulti R (p + 1) v ⊗ₜ[R] s)) =
      homogeneousKoszulDifferential T N p q
        (ExteriorAlgebra.powMapₛₗ (p + 1) φ u (exteriorPower.ιMulti R (p + 1) v) ⊗ₜ[T]
          SymPow.symMapₛₗ q φ u s) := by
  simp only [homogeneousKoszulDifferential, ExteriorAlgebra.powMapₛₗ_ιMulti,
    koszulDifferential_tmul, map_sum, map_zsmul, TensorProduct.map_tmul, restrict_sym_mul]
  <;> rfl

theorem restrict_koszul (p q : ℕ)
    (z : (⋀[R]^(p + 1) M) ⊗[R] SymPow.symmetricPower q R M) :
    TensorProduct.map (ExteriorAlgebra.powMapₛₗ p φ u) (SymPow.symMapₛₗ (q + 1) φ u)
        (homogeneousKoszulDifferential R M p q z) =
      homogeneousKoszulDifferential T N p q
        (TensorProduct.map (ExteriorAlgebra.powMapₛₗ (p + 1) φ u)
          (SymPow.symMapₛₗ q φ u) z) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul t s =>
    have ht : t ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (p + 1)
        (M := M))) := by
      rw [exteriorPower.ιMulti_span]
      exact Submodule.mem_top
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨v, rfl⟩ := ht
      rw [TensorProduct.map_tmul]
      exact restrict_koszul_wedge φ u p q v s
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y _ _ hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | smul a x _ hx =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]

end QHD.StacksBridge.Noether
