import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic

/-! # The normal derivative on an affine SNC chart

Write xᵢ for equations and express the target as the sum of the
quotients by (xᵢ). At a maximal ideal at most two equations vanish.
A two-by-two minor gives a vector killing the second equation. A
product of the remaining equations makes its image supported on one
summand. The coefficient ideal then cannot be proper. -/

noncomputable section

namespace QHD.Log

structure AffineNormal (ι K R T N : Type*) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N] where
  x : ι → R
  fields : T →ₗ[R] Derivation K R R
  quotient : (ι → R) →ₗ[R] N
  onto : Function.Surjective quotient
  zero : ∀ a, quotient a = 0 ↔ ∀ i, x i ∣ a i

namespace AffineNormal

variable {ι K R T N : Type*} [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup T] [Module R T] [AddCommGroup N] [Module R N]
    (D : AffineNormal ι K R T N)

def jacobian : T →ₗ[R] (ι → R) where
  toFun v i := D.fields v (D.x i)
  map_add' v w := by rw [map_add] <;> rfl
  map_smul' c v := by rw [map_smul] <;> rfl

def normal : T →ₗ[R] N := D.quotient.comp D.jacobian

theorem kernel (v : T) : D.normal v = 0 ↔ ∀ i, D.x i ∣ D.fields v (D.x i) :=
  D.zero _

structure Transverse : Prop where
  smooth : ∀ (p : Ideal R), p.IsMaximal → ∀ i, D.x i ∈ p →
    (∀ j, D.x j ∈ p → j = i) → ∃ v, D.jacobian v i ∉ p
  crossing : ∀ (p : Ideal R), p.IsMaximal → ∀ i j, j ≠ i → D.x i ∈ p → D.x j ∈ p →
    ∃ v w, D.jacobian v i * D.jacobian w j - D.jacobian w i * D.jacobian v j ∉ p
  atMostTwo : ∀ (p : Ideal R), p.IsMaximal → ∀ i j, j ≠ i → D.x i ∈ p → D.x j ∈ p →
    ∀ k, D.x k ∈ p → k = i ∨ k = j

variable {D}

private theorem Transverse.vector (h : D.Transverse) (p : Ideal R) (hp : p.IsMaximal)
    (i : ι) (hi : D.x i ∈ p) :
    ∃ v, D.jacobian v i ∉ p ∧ ∀ j, j ≠ i → D.x j ∈ p → D.jacobian v j = 0 := by
  by_cases e : ∃ j, j ≠ i ∧ D.x j ∈ p
  · obtain ⟨j,hji,hj⟩ := e
    obtain ⟨v,w,hm⟩ := h.crossing p hp i j hji hi hj
    refine ⟨D.jacobian w j • v - D.jacobian v j • w,?_,?_⟩
    · simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rwa [mul_comm (D.jacobian w j),mul_comm (D.jacobian v j)]
    · intro k hki hk
      obtain rfl := (h.atMostTwo p hp i j hji hi hj k hk).resolve_left hki
      simp only [map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_comm,sub_self]
  · have one : ∀ j, D.x j ∈ p → j = i := fun j hj => by
      by_contra hji
      exact e ⟨j,hji,hj⟩
    obtain ⟨v,hv⟩ := h.smooth p hp i hi one
    exact ⟨v,hv,fun j hji hj => (hji (one j hj)).elim⟩

variable [DecidableEq ι]

private def column (i : ι) : R →ₗ[R] (ι → R) where
  toFun c j := if j = i then c else 0
  map_add' a b := by ext j; by_cases h : j = i <;> simp [h]
  map_smul' a b := by ext j; by_cases h : j = i <;> simp [h]

variable (D)

def coefficients (i : ι) : Ideal R :=
  (LinearMap.range D.normal).comap (D.quotient.comp (column i))

theorem mem_coefficients (i : ι) (s : R) :
    s ∈ D.coefficients i ↔
      ∃ v, ∀ j, D.x j ∣ D.jacobian v j - (if j = i then s else 0) := by
  change (∃ v, D.quotient (D.jacobian v) = D.quotient (column i s)) ↔ _
  apply exists_congr
  intro v
  rw [← sub_eq_zero,← map_sub,D.zero] <;> rfl

variable {D} [Fintype ι]

theorem Transverse.full (h : D.Transverse) (i : ι) : D.coefficients i = ⊤ := by
  classical
  by_contra hn
  obtain ⟨p,hp,le⟩ := Ideal.exists_le_maximal _ hn
  letI : p.IsPrime := hp.isPrime
  have hi : D.x i ∈ p := by
    apply le
    refine (D.mem_coefficients i _).mpr ⟨0,?_⟩
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  obtain ⟨v,hv,hz⟩ := h.vector p hp i hi
  let S := Finset.univ.filter fun k => D.x k ∉ p
  let c := ∏ k ∈ S, D.x k
  have hc : c ∉ p := by
    intro he
    obtain ⟨k,hk,hkp⟩ := (Ideal.IsPrime.prod_mem_iff (s := S) (x := D.x) (p := p)).mp he
    exact (Finset.mem_filter.mp hk).2 hkp
  apply hp.isPrime.mul_notMem hc hv
  apply le
  refine (D.mem_coefficients i _).mpr ⟨c • v,?_⟩
  intro j
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hji : j = i
  · subst j
    simp
  rw [if_neg hji,sub_zero]
  by_cases hj : D.x j ∈ p
  · rw [hz j hji hj,mul_zero]
    exact dvd_zero _
  · have hm : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem D.x hm) _

theorem Transverse.surjective (h : D.Transverse) : Function.Surjective D.normal := by
  intro y
  obtain ⟨a,rfl⟩ := D.onto y
  have he : a = ∑ i, column i (a i) := by
    funext j
    rw [Finset.sum_apply]
    simp [column]
  have hmem : D.quotient a ∈ LinearMap.range D.normal := by
    rw [he,map_sum]
    apply Submodule.sum_mem
    intro i _
    change a i ∈ D.coefficients i
    rw [h.full]
    exact Submodule.mem_top
  exact LinearMap.mem_range.mp hmem

end AffineNormal
end QHD.Log

#print axioms QHD.Log.AffineNormal.kernel
#print axioms QHD.Log.AffineNormal.Transverse.full
#print axioms QHD.Log.AffineNormal.Transverse.surjective
