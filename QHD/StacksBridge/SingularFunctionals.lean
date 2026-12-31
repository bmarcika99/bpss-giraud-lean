import QHD.Deformation.SingularPairs

/-! # Evaluation of cochains on rational homology

The chain spaces need not be finite. A functional on homology extends
from cycles to all chains. A functional vanishing on cycles factors
through the outgoing differential, hence is a coboundary.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
universe u

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open QHD.Deformation.RationalHomology

variable (L : Type u) [Field L] [CharZero L]

abbrev values (M : ModuleCat.{0} ℚ) : ModuleCat.{u} L := ModuleCat.of L (M →ₗ[ℚ] L)

def transposeQ {M N : ModuleCat.{0} ℚ} (f : M ⟶ N) : values L N ⟶ values L M :=
  ModuleCat.ofHom {
    toFun := fun φ => (φ : N →ₗ[ℚ] L).comp f.hom
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

theorem transpose_zero {M N : ModuleCat.{0} ℚ} :
    transposeQ L (0 : M ⟶ N) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro x
  exact map_zero (φ : N →ₗ[ℚ] L)

theorem transpose_comp {M N P : ModuleCat.{0} ℚ} (f : M ⟶ N) (g : N ⟶ P) :
    transposeQ L g ≫ transposeQ L f = transposeQ L (f ≫ g) := rfl

variable (S : ShortComplex (ModuleCat.{0} ℚ))

abbrev dualRow : ShortComplex (ModuleCat.{u} L) :=
  ShortComplex.mk (transposeQ L S.g) (transposeQ L S.f)
    (by rw [transpose_comp, S.zero, transpose_zero])

abbrev cycleQuotient := LinearMap.ker S.g.hom ⧸ LinearMap.range S.moduleCatToCycles

def onCycles (φ : LinearMap.ker (dualRow L S).g.hom) : cycleQuotient S →ₗ[ℚ] L :=
  (LinearMap.range S.moduleCatToCycles).liftQ
    ((φ.val : S.X₂ →ₗ[ℚ] L).comp (LinearMap.ker S.g.hom).subtype) (by
      rintro _ ⟨x, rfl⟩
      have h : (φ.val : S.X₂ →ₗ[ℚ] L).comp S.f.hom = 0 := φ.property
      exact LinearMap.congr_fun h x)

def evaluate : LinearMap.ker (dualRow L S).g.hom →ₗ[L] (cycleQuotient S →ₗ[ℚ] L) where
  toFun := onCycles L S
  map_add' φ ψ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (LinearMap.range S.moduleCatToCycles).mkQ_surjective x
    rfl
  map_smul' c φ := by
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (LinearMap.range S.moduleCatToCycles).mkQ_surjective x
    rfl

theorem evaluate_surjective : Function.Surjective (evaluate L S) := by
  intro t
  let B := LinearMap.range S.moduleCatToCycles
  obtain ⟨φ, hφ⟩ := (t.comp B.mkQ).exists_extend
  have hc : φ ∈ LinearMap.ker (dualRow L S).g.hom := by
    change φ.comp S.f.hom = 0
    apply LinearMap.ext
    intro x
    have hz : B.mkQ (S.moduleCatToCycles x) = 0 :=
      (Submodule.Quotient.mk_eq_zero B).mpr ⟨x, rfl⟩
    change φ (S.f x) = 0
    exact (LinearMap.congr_fun hφ (S.moduleCatToCycles x)).trans
      ((congrArg t hz).trans (map_zero t))
  refine ⟨⟨φ, hc⟩, ?_⟩
  apply LinearMap.ext
  intro x
  obtain ⟨z, rfl⟩ := B.mkQ_surjective x
  exact LinearMap.congr_fun hφ z

theorem through_range {M N : Type} [AddCommGroup M] [Module ℚ M]
    [AddCommGroup N] [Module ℚ N] (g : M →ₗ[ℚ] N)
    (φ : M →ₗ[ℚ] L) (h : LinearMap.ker g ≤ LinearMap.ker φ) :
    ∃ ψ : N →ₗ[ℚ] L, ψ.comp g = φ := by
  let t := (LinearMap.ker g).liftQ φ h
  obtain ⟨ψ, hψ⟩ := (t.comp g.quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨ψ, ?_⟩
  apply LinearMap.ext
  intro x
  have he := LinearMap.congr_fun hψ (g.quotKerEquivRange ((LinearMap.ker g).mkQ x))
  change ψ (g x) = t (g.quotKerEquivRange.symm
    (g.quotKerEquivRange ((LinearMap.ker g).mkQ x))) at he
  rw [LinearEquiv.symm_apply_apply] at he
  exact he

theorem evaluate_kernel :
    LinearMap.range (dualRow L S).moduleCatToCycles = LinearMap.ker (evaluate L S) := by
  apply le_antisymm
  · rintro _ ⟨ψ, rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    obtain ⟨z, rfl⟩ := (LinearMap.range S.moduleCatToCycles).mkQ_surjective x
    change (ψ : S.X₃ →ₗ[ℚ] L) (S.g.hom z.val) = 0
    rw [LinearMap.mem_ker.mp z.property, map_zero]
  · intro φ h
    have hz : LinearMap.ker S.g.hom ≤ LinearMap.ker (φ.val : S.X₂ →ₗ[ℚ] L) := by
      intro z hz
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp h)
        ((LinearMap.range S.moduleCatToCycles).mkQ ⟨z, hz⟩)
    obtain ⟨ψ, hψ⟩ := through_range L S.g.hom φ.val hz
    exact ⟨ψ, Subtype.ext hψ⟩

end QHD.StacksBridge.HodgeComparison
