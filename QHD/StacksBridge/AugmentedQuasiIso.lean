import QHD.StacksBridge.CochainQuotient
import Mathlib.Algebra.Homology.QuasiIso

/-! # A criterion for an augmented complex of modules

Use the actual lift to cycles in degree zero. The coefficient module
need not be a field. In the application the ring is a stalk.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

variable {R : Type} [Ring R]

theorem augmentation_cycles_iso {S T : ShortComplex (ModuleCat.{0} R)} (φ : S ⟶ T)
    (hs : S.f = 0) (hs' : S.g = 0) (ht : T.f = 0)
    (hinj : Function.Injective φ.τ₂)
    (hker : ∀ a : T.X₂, T.g a = 0 → ∃ b : S.X₂, φ.τ₂ b = a) :
    ShortComplex.QuasiIso φ := by
  have hc : φ.τ₂ ≫ T.g = 0 := by rw [φ.comm₂₃, hs', zero_comp]
  let k := T.liftCycles φ.τ₂ hc
  have hk (a : S.X₂) : T.iCycles (k a) = φ.τ₂ a :=
    congrArg (fun m : S.X₂ ⟶ T.X₂ => m a) (T.liftCycles_i φ.τ₂ hc)
  apply (ShortComplex.quasiIso_iff_isIso_liftCycles φ hs hs' ht).mpr
  change IsIso k
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro a b hab
    apply hinj
    rw [← hk, ← hk, hab]
  · intro z
    have hz : T.g (T.iCycles z) = 0 :=
      congrArg (fun m : T.cycles ⟶ T.X₃ => m z) T.iCycles_g
    obtain ⟨a, ha⟩ := hker _ hz
    exact ⟨a, (ModuleCat.mono_iff_injective T.iCycles).mp inferInstance
      ((hk a).trans ha)⟩

theorem augmented_quasiIso {A B : CochainComplex (ModuleCat.{0} R) ℤ} (φ : A ⟶ B)
    (hA : ∀ i : ℤ, i ≠ 0 → IsZero (A.X i))
    (hB : ∀ i : ℤ, i < 0 → IsZero (B.X i))
    (hinj : Function.Injective (φ.f 0))
    (hker : ∀ a : B.X 0, B.d 0 1 a = 0 → ∃ b : A.X 0, φ.f 0 b = a)
    (hpos : ∀ i : ℤ, 0 < i → ∀ a : B.X i, B.d i (i+1) a = 0 →
      ∃ b : B.X (i-1), B.d (i-1) i b = a) : QuasiIso φ := by
  apply (quasiIso_iff φ).mpr
  intro i
  have hp : (ComplexShape.up ℤ).prev i = i-1 :=
    (ComplexShape.up ℤ).prev_eq' (show (i-1 : ℤ) + 1 = i by omega)
  have hn : (ComplexShape.up ℤ).next i = i+1 := (ComplexShape.up ℤ).next_eq' rfl
  by_cases hi : i = 0
  · subst i
    have hp0 : (ComplexShape.up ℤ).prev 0 = -1 := by simpa using hp
    apply (quasiIsoAt_iff' φ (-1) 0 1 hp0 hn).mpr
    apply augmentation_cycles_iso
    · exact (hA (-1) (by decide)).eq_of_src _ _
    · exact (hA 1 (by decide)).eq_of_tgt _ _
    · exact (hB (-1) (by decide)).eq_of_src _ _
    · exact hinj
    · exact hker
  · apply (quasiIsoAt_iff_exactAt φ i (.of_isZero (hA i hi))).mpr
    by_cases h : i < 0
    · exact .of_isZero (hB i h)
    apply (HomologicalComplex.exactAt_iff' (K := B)
      (i := i-1) (j := i) (k := i+1) hp hn).mpr
    exact (ShortComplex.moduleCat_exact_iff _).mpr (hpos i (by omega))

end QHD.StacksBridge.HodgeComparison
