import QHD.Deformation.SingularPairs

/-! # A degreewise surjection with acyclic kernel -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {L : Type u} [Field L] {A B : CochainComplex (ModuleCat.{u} L) ℤ}
  (π : A ⟶ B)

/-- A primitive of a cocycle in the kernel must itself lie in the kernel. -/
def KernelPrimitives : Prop :=
  ∀ (i : ℤ) (x : A.X i), π.f i x = 0 → A.d i (i+1) x = 0 →
    ∃ y : A.X (i-1), π.f (i-1) y = 0 ∧ A.d (i-1) i y = x

theorem kernel_acyclic (hp : KernelPrimitives π) (n : ℤ) :
    IsZero ((kernel π).homology n) := by
  let k := kernel.ι π
  let S := ShortComplex.mk k π (kernel.condition π)
  have ex (i : ℤ) : Function.Exact (k.f i) (π.f i) := by
    let F := HomologicalComplex.eval (ModuleCat.{u} L) (ComplexShape.up ℤ) i
    have he : S.Exact := ShortComplex.kernelSequence_exact π
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (S.map F)).mp
      (he.map F)
  have inj (i : ℤ) : Function.Injective (k.f i) := by
    let F := HomologicalComplex.eval (ModuleCat.{u} L) (ComplexShape.up ℤ) i
    exact (ModuleCat.mono_iff_injective (F.map (kernel.ι π))).mp inferInstance
  have sq (i j : ℤ) (x : (kernel π).X i) :
      A.d i j (k.f i x) = k.f j ((kernel π).d i j x) :=
    congrArg (fun f : (kernel π).X i ⟶ A.X j => f x) (k.comm i j)
  have hi : (ComplexShape.up ℤ).prev n = n-1 :=
    (ComplexShape.up ℤ).prev_eq' (show (n-1 : ℤ) + 1 = n by omega)
  have hk : (ComplexShape.up ℤ).next n = n+1 := (ComplexShape.up ℤ).next_eq' rfl
  apply HomologicalComplex.ExactAt.isZero_homology
  apply (HomologicalComplex.exactAt_iff' (K := kernel π)
    (i := n-1) (j := n) (k := n+1) hi hk).mpr
  apply (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr
  intro x
  change (kernel π).d n (n+1) x = 0 ↔ ∃ y, (kernel π).d (n-1) n y = x
  constructor
  · intro hx
    have hx' : A.d n (n+1) (k.f n x) = 0 := by
      rw [sq, hx]
      exact map_zero (k.f (n+1)).hom
    obtain ⟨y, hy, dy⟩ := hp n (k.f n x) ((ex n _).mpr ⟨x, rfl⟩) hx'
    obtain ⟨z, rfl⟩ := (ex (n-1) y).mp hy
    exact ⟨z, inj n ((sq _ _ z).symm.trans dy)⟩
  · rintro ⟨y, rfl⟩
    exact ((kernel π).sc' (n-1) n (n+1)).moduleCat_zero_apply y

/-- Apply the homology sequence in degrees n and n+1. -/
def quotientEquiv (onto : ∀ i, Function.Surjective (π.f i))
    (hp : KernelPrimitives π) (n : ℤ) : A.homology n ≃ₗ[L] B.homology n := by
  letI : Epi π := HomologicalComplex.epi_of_epi_f π
    (fun i => (ModuleCat.epi_iff_surjective _).mpr (onto i))
  let S := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have he : S.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact π) inferInstance inferInstance
  have hf : HomologicalComplex.homologyMap S.f n = 0 :=
    (kernel_acyclic π hp n).eq_of_src _ _
  have hd : he.δ n (n+1) rfl = 0 := (kernel_acyclic π hp (n+1)).eq_of_tgt _ _
  letI : Mono (HomologicalComplex.homologyMap π n) :=
    (ShortComplex.exact_iff_mono _ hf).mp (he.homology_exact₂ n)
  letI : Epi (HomologicalComplex.homologyMap π n) :=
    (ShortComplex.exact_iff_epi _ hd).mp (he.homology_exact₃ n (n+1) rfl)
  letI := isIso_of_mono_of_epi (HomologicalComplex.homologyMap π n)
  exact (asIso (HomologicalComplex.homologyMap π n)).toLinearEquiv

end QHD.StacksBridge.HodgeComparison
