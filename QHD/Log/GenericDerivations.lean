import QHD.Log.NormalAction
import Mathlib.RingTheory.Etale.Kaehler

/-! # Derivations at the generic point

Use the localization isomorphism for Kähler differentials to extend
a derivation. The ordered volume convention assigns (-δ η, δ ξ) to δ.
Agreement on the affine ring determines the rational vector uniquely.
-/

noncomputable section

namespace QHD.Log

set_option maxHeartbeats 800000

variable {K R H : Type*} [Field K] [CommRing R] [Field H]
    [Algebra K R] [Algebra K H] {j : R →+* H}

namespace GenericDerivation

theorem extend [Algebra R H] [IsScalarTower K R H] [IsFractionRing R H]
    (δ : Derivation K R R) :
    ∃ Δ : Derivation K H H, ∀ z : R, Δ (algebraMap R H z) = algebraMap R H (δ z) := by
  letI : Algebra.FormallyEtale R H :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := H) (nonZeroDivisors R)
  let a := (Algebra.linearMap R H).comp δ.liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K R H
  let b := (a.liftBaseChange H).comp e.symm.toLinearMap
  refine ⟨b.compDer (KaehlerDifferential.D K H),?_⟩
  intro z
  change a.liftBaseChange H
    (e.symm (KaehlerDifferential.D K H (algebraMap R H z))) = _
  unfold e
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul,one_smul]
  change algebraMap R H (δ.liftKaehlerDifferential (KaehlerDifferential.D K R z)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

theorem ext [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    {δ ε : Derivation K H H} (h : ∀ z : R, δ (j z) = ε (j z)) : δ = ε := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  apply Derivation.ext
  intro y
  obtain ⟨x,t,_,e⟩ := IsFractionRing.div_surjective R y
  change j x / j t = y at e
  rw [← e,Derivation.leibniz_div,Derivation.leibniz_div,h,h]

end GenericDerivation

namespace Coordinates

variable (b : Coordinates K H) {n : ℕ} {hn : (n : H) ≠ 0} {f : H} {hf : f ≠ 0}

theorem action_vector (δ : Derivation K H H) (z : H) :
    (b.plane n hn f hf).action (-δ b.η,δ b.ξ) z = δ z := by
  change δ b.ξ * b.D z - (-δ b.η) * b.E z = _
  rw [neg_mul,sub_neg_eq_add]
  exact (b.chain δ z).symm

theorem vector_ext [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    {v w : H × H}
    (h : ∀ z, (b.plane n hn f hf).action v (j z) =
      (b.plane n hn f hf).action w (j z)) : v = w := by
  have e := GenericDerivation.ext fr h
  have hx := Derivation.congr_fun e b.ξ
  have hy := Derivation.congr_fun e b.η
  change v.2 * b.D b.ξ - v.1 * b.E b.ξ = w.2 * b.D b.ξ - w.1 * b.E b.ξ at hx
  change v.2 * b.D b.η - v.1 * b.E b.η = w.2 * b.D b.η - w.1 * b.E b.η at hy
  simp only [b.values.1.1,b.values.1.2,mul_one,mul_zero,sub_zero] at hx
  simp only [b.values.2.1,b.values.2.2,mul_zero,mul_one,zero_sub,neg_inj] at hy
  exact Prod.ext hy hx

theorem exists_vector (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (δ : Derivation K R R) :
    ∃ v, ∀ z, j (δ z) = (b.plane n hn f hf).action v (j z) := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  letI : IsScalarTower K R H := IsScalarTower.of_algebraMap_eq fun k => (base k).symm
  obtain ⟨Δ,hΔ⟩ := GenericDerivation.extend (H := H) δ
  exact ⟨(-Δ b.η,Δ b.ξ),fun z => (hΔ z).symm.trans
    (b.action_vector (hn := hn) (hf := hf) Δ (j z)).symm⟩

end Coordinates

end QHD.Log

#print axioms QHD.Log.GenericDerivation.extend
#print axioms QHD.Log.Coordinates.vector_ext
#print axioms QHD.Log.Coordinates.exists_vector
