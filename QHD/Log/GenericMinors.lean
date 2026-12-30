import QHD.Log.ExteriorSplitting
import QHD.Log.GenericDerivations

/-! # The determinant calculation at the generic point

Use the ordered rational coordinates throughout. The two determinants
transform inversely. Restriction to affine functions detects the
coefficient of a rational bivector.
-/

noncomputable section

universe u v w

namespace QHD.Log.Volume

set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000

variable {K R : Type u} [Field K] [CommRing R] [Algebra K R]
variable {H : Type w} [Field H] [Algebra K H] {j : R →+* H}

def jacobian (b : Coordinates K H) (x y : H) : H :=
  b.D x * b.E y - b.D y * b.E x

def area (b : Coordinates K H) (δ ε : Derivation K H H) : H :=
  δ b.ξ * ε b.η - ε b.ξ * δ b.η

theorem determinant (b : Coordinates K H) (δ ε : Derivation K H H) (x y : H) :
    δ x * ε y - ε x * δ y = area b δ ε * jacobian b x y := by
  calc
    _ = (δ b.ξ * b.D x + δ b.η * b.E x) * (ε b.ξ * b.D y + ε b.η * b.E y) -
        (ε b.ξ * b.D x + ε b.η * b.E x) * (δ b.ξ * b.D y + δ b.η * b.E y) := by
      rw [← b.chain δ x,← b.chain ε y,← b.chain ε x,← b.chain δ y]
    _ = _ := by unfold area jacobian; ring

variable (s : Splitting K R)

theorem lift_fields [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k) :
    ∃ Δ : Fin s.size → Derivation K H H, ∀ i z, Δ i (j z) = j (s.v i z) := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  letI : IsScalarTower K R H := IsScalarTower.of_algebraMap_eq fun k => (base k).symm
  choose Δ hΔ using fun i => GenericDerivation.extend (H := H) (s.v i)
  exact ⟨Δ,hΔ⟩

private def atPoint (K : Type u) [Field K] [Algebra K H] (z : H) :
    Derivation K H H →ₗ[H] H where
  toFun δ := δ z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (Δ : Fin s.size → Derivation K H H)
    (lift : ∀ i z, Δ i (j z) = j (s.v i z))

include lift in
theorem field_identity [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (δ : Derivation K H H) (z : H) :
    (∑ i, δ (j (s.z i)) * Δ i z) = δ z := by
  let A := ∑ i, δ (j (s.z i)) • Δ i
  have act (x : H) : A x = ∑ i, δ (j (s.z i)) * Δ i x := by
    change atPoint K x A = _
    unfold A
    simp only [map_sum,map_smul,smul_eq_mul] <;> rfl
  have he : A = δ := by
    apply GenericDerivation.ext fr
    intro x
    rw [act]
    simp only [lift]
    exact s.generic base δ x
  rw [← act,he]

private theorem contract {I : Type*} [Fintype I] (D E a b : I → H) :
    (∑ i, ∑ k, a i * (b k * (D i * E k - D k * E i))) =
      (∑ i, D i * a i) * (∑ k, E k * b k) - (∑ i, E i * a i) * (∑ k, D k * b k) := by
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

include lift in
theorem sum_one [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k) (b : Coordinates K H)
    (h : H) (hh : h + h = 1) :
    (∑ t : Fin s.size × Fin s.size,
      h * jacobian b (j (s.z t.1)) (j (s.z t.2)) * area b (Δ t.1) (Δ t.2)) = 1 := by
  let f := fun i k => jacobian b (j (s.z i)) (j (s.z k))
  have skew (i k) : f k i = -f i k := by unfold f jacobian; ring
  refine (sum_minors h hh f skew (fun i => Δ i b.ξ) (fun i => Δ i b.η)).trans ?_
  refine (contract (fun i => b.D (j (s.z i))) (fun i => b.E (j (s.z i)))
    (fun i => Δ i b.ξ) (fun i => Δ i b.η)).trans ?_
  have eq := field_identity s Δ lift fr base
  rw [eq b.D b.ξ,eq b.E b.η,eq b.E b.ξ,eq b.D b.η,
    b.values.1.1,b.values.2.2,b.values.1.2,b.values.2.1]
  ring

theorem half (K : Type u) (R : Type w) [Field K] [NeZero (2 : K)] [CommRing R] [Algebra K R] :
    ∃ h : R, h + h = 1 := by
  refine ⟨algebraMap K R (2 : K)⁻¹,?_⟩
  rw [← map_add,← two_mul,mul_inv_cancel₀ (NeZero.ne (2 : K)),map_one]

theorem detect [NeZero (2 : K)] [IsDomain R]
    [Module.Finite R (KaehlerDifferential K R)] [Module.Projective R (KaehlerDifferential K R)]
    (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k) (b : Coordinates K H)
    {x y : H} (eq : ∀ a c, x * jacobian b (j a) (j c) = y * jacobian b (j a) (j c)) :
    x = y := by
  obtain ⟨q⟩ := exists_splitting (K := K) (R := R)
  obtain ⟨D,hD⟩ := lift_fields q fr base
  obtain ⟨r,hr⟩ := half K H
  have e := sum_one q D hD fr base b r hr
  refine (mul_one x).symm.trans (Eq.trans ?_ (mul_one y))
  rw [← e,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  linear_combination r * area b (D t.1) (D t.2) * eq (q.z t.1) (q.z t.2)

end QHD.Log.Volume
