import QHD.StacksBridge.ComplexPolynomialDifferential
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Completing a Jacobian minor by two coordinate projections

Rows of the minor index the selected variables, columns the equations.
The directional derivative therefore uses multiplication by a row vector.
-/

noncomputable section

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 260000

variable {ι σ : Type} [Fintype ι] [Fintype σ]

theorem two_free_coordinates (t : σ → ι) (ht : Function.Injective t)
    (hd : Nat.card ι - Nat.card σ = 2) :
    ∃ i j : ι, i ≠ j ∧ i ∉ Set.range t ∧ j ∉ Set.range t ∧
      ∀ l : ι, l ∈ Set.range t ∨ l = i ∨ l = j := by
  classical
  have hc : Nat.card ((Set.range t)ᶜ : Set ι) = 2 := by
    have h := Nat.card_congr (Equiv.Set.sumCompl (Set.range t))
    rw [Nat.card_sum, Nat.card_range_of_injective ht] at h
    omega
  let e := (Finite.equivFinOfCardEq hc).symm
  refine ⟨(e 0).val, (e 1).val, ?_, (e 0).property, (e 1).property, ?_⟩
  · intro h
    exact (zero_ne_one : (0 : Fin 2) ≠ 1) (e.injective (Subtype.ext h))
  · intro l
    by_cases h : l ∈ Set.range t
    · exact Or.inl h
    right
    obtain ⟨k, hk⟩ := e.surjective ⟨l, h⟩
    have hkl : l = (e k).val := (congrArg Subtype.val hk).symm
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact Or.inl hkl
    · exact Or.inr hkl

variable [DecidableEq ι]

omit [Fintype ι] in
theorem expand_supported (t : σ → ι) (ht : Function.Injective t) (v : ι → ℂ)
    (hs : ∀ l, l ∉ Set.range t → v l = 0) :
    v = ∑ k : σ, v (t k) • coordinateVector (t k) := by
  funext l
  rw [Finset.sum_apply]
  by_cases h : l ∈ Set.range t
  · obtain ⟨k, rfl⟩ := h
    rw [Finset.sum_eq_single k]
    · simp [coordinateVector]
    · intro k' _ hne
      have ne : t k ≠ t k' := fun e => hne (ht e.symm)
      simp [coordinateVector, Pi.smul_apply, ne]
    · simp
  · rw [hs l h]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have ne : l ≠ t k := fun e => h ⟨k, e.symm⟩
    simp [coordinateVector, Pi.smul_apply, ne]

theorem differential_on_minor (t : σ → ι) (ht : Function.Injective t)
    (L : (ι → ℂ) →L[ℂ] (σ → ℂ)) (M : Matrix σ σ ℂ)
    (hm : ∀ k j, L (coordinateVector (t k)) j = M k j)
    (v : ι → ℂ) (hs : ∀ l, l ∉ Set.range t → v l = 0) :
    L v = Matrix.vecMul (v ∘ t) M := by
  calc
    L v = L (∑ k : σ, v (t k) • coordinateVector (t k)) :=
      congrArg L (expand_supported t ht v hs)
    _ = Matrix.vecMul (v ∘ t) M := by
      rw [map_sum]
      funext j
      rw [Finset.sum_apply, Matrix.vecMul_apply_eq_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, hm, Function.comp_apply]

variable [DecidableEq σ]

theorem augmented_bijective (t : σ → ι) (ht : Function.Injective t)
    (hd : Nat.card ι - Nat.card σ = 2) (i j : ι)
    (cover : ∀ l : ι, l ∈ Set.range t ∨ l = i ∨ l = j)
    (L : (ι → ℂ) →L[ℂ] (σ → ℂ)) (M : Matrix σ σ ℂ)
    (hM : IsUnit M.det) (hm : ∀ k r, L (coordinateVector (t k)) r = M k r)
    (D : (ι → ℂ) →L[ℂ] ((ℂ × ℂ) × (σ → ℂ)))
    (hD : ∀ v, D v = ((v i, v j), L v)) : Function.Bijective D := by
  have inj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro v hv
    rw [hD] at hv
    have hi : v i = 0 := congrArg (fun w : (ℂ × ℂ) × (σ → ℂ) => w.1.1) hv
    have hj : v j = 0 := congrArg (fun w : (ℂ × ℂ) × (σ → ℂ) => w.1.2) hv
    have hl : L v = 0 := congrArg Prod.snd hv
    have hs (l : ι) (h : l ∉ Set.range t) : v l = 0 := by
      rcases (cover l).resolve_left h with e | e
      · exact (congrArg v e).trans hi
      · exact (congrArg v e).trans hj
    have he := differential_on_minor t ht L M hm v hs
    have hz : v ∘ t = 0 :=
      (Matrix.vecMul_injective_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr hM))
        (he.symm.trans (hl.trans (Matrix.zero_vecMul M).symm))
    funext l
    by_cases h : l ∈ Set.range t
    · obtain ⟨k, rfl⟩ := h
      exact congrFun hz k
    · exact hs l h
  have dims : Module.finrank ℂ (ι → ℂ) = Module.finrank ℂ ((ℂ × ℂ) × (σ → ℂ)) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hd
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_self]
    omega
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) dims).mp inj⟩

end QHD.StacksBridge.Analytification
