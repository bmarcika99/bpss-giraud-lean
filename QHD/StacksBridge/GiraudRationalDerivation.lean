import QHD.Log.GenericDerivations

/-! # Clearing the poles of a base derivation

On a finite type birational chart R over A, each chart function has
a base denominator avoiding any prescribed prime off the exceptional
divisor. Apply the radical criterion to its derivative, then take a
common exponent for finitely many algebra generators.
-/

noncomputable section

namespace QHD.StacksBridge.TangentLift

open QHD.Log

set_option maxHeartbeats 1500000

variable {K A R : Type*} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [IsDomain R]

def Fractions (π : A →+* R) : Prop :=
  ∀ z : R, ∃ a b, π b ≠ 0 ∧ π a = π b * z

/-- Two lifts with the same multiplier agree even when the multiplier
vanishes on the exceptional divisor. -/
theorem unique {π : A →+* R} (frac : Fractions π)
    {d e : Derivation K R R} (eq : ∀ a, d (π a) = e (π a)) : d = e := by
  apply Derivation.ext
  intro z
  obtain ⟨a,b,hb,ha⟩ := frac z
  have he := eq a
  rw [ha,d.leibniz,e.leibniz,eq b] at he
  simp only [smul_eq_mul] at he
  exact mul_left_cancel₀ hb (add_right_cancel he)

/-- The chart and base have the same generic field. -/
theorem fraction_field (π : A →+* R) (inj : Function.Injective π) (frac : Fractions π) :
    letI := π.toAlgebra
    IsFractionRing A (FractionRing R) := by
  let j := algebraMap R (FractionRing R)
  letI : Algebra A R := π.toAlgebra
  have hi : Function.Injective j := IsFractionRing.injective R (FractionRing R)
  letI : FaithfulSMul A (FractionRing R) :=
    (faithfulSMul_iff_algebraMap_injective A (FractionRing R)).mpr (hi.comp inj)
  refine IsFractionRing.of_field A (FractionRing R) (fun z => ?_)
  obtain ⟨r,s,_,hz⟩ := IsFractionRing.div_surjective R z
  obtain ⟨a,b,hb,ha⟩ := frac r
  obtain ⟨c,d,hd,hc⟩ := frac s
  refine ⟨a*d,b*c,?_⟩
  change z = j (π (a*d)) / j (π (b*c))
  have hn : j (π b) * j (π d) ≠ 0 :=
    mul_ne_zero ((map_ne_zero_iff j hi).mpr hb) ((map_ne_zero_iff j hi).mpr hd)
  change j r / j s = z at hz
  rw [← hz,map_mul π,map_mul π,ha,hc]
  simp only [map_mul j]
  rw [show j (π b) * j r * j (π d) = j (π b) * j (π d) * j r by ring,
    ← mul_assoc (j (π b)) (j (π d)),mul_div_mul_left _ _ hn]

/-- The multiplier ideal of a single rational derivative. -/
def multipliers {F : Type*} [Field F] (j : R →+* F) (z : F) : Ideal R where
  carrier := {t | ∃ u, j u = j t * z}
  zero_mem' := ⟨0,by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro a b ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u+v,by rw [map_add,hu,hv,map_add,add_mul]⟩
  smul_mem' := by
    rintro a b ⟨u,hu⟩
    exact ⟨a*u,by rw [smul_eq_mul,map_mul,hu,map_mul,mul_assoc]⟩

/-- Regularity outside V(g) suffices for one exponent on the whole ring. -/
theorem clear_poles (π : A →+* R) (inj : Function.Injective π) (frac : Fractions π)
    (scalar : ∀ k : K, π (algebraMap K A k) = algebraMap K R k) (ft : π.FiniteType)
    (g : R) (away : ∀ p : Ideal R, p.IsPrime → g ∉ p → ∀ z : R,
      ∃ a b, π b ∉ p ∧ π a = π b * z)
    (D : Derivation K A A) :
    ∃ (n : ℕ) (d : Derivation K R R), ∀ a, d (π a) = g ^ n * π (D a) := by
  classical
  let F := FractionRing R
  let j := algebraMap R F
  have hj : Function.Injective j := IsFractionRing.injective R F
  letI : Algebra A R := π.toAlgebra
  -- Keep the fraction-field module structures supplied by OreLocalization.
  -- In particular, do not install competing `Algebra.toSMul` structures on F.
  letI : IsScalarTower A R F := IsScalarTower.of_algebraMap_eq' rfl
  have hscalar : ∀ k : K,
      algebraMap K F k = algebraMap A F (algebraMap K A k) := by
    intro k
    change j (algebraMap K R k) = j (π (algebraMap K A k))
    exact congrArg j (scalar k).symm
  letI : IsScalarTower K A F := IsScalarTower.of_algebraMap_eq hscalar
  letI : IsFractionRing A F := fraction_field π inj frac
  obtain ⟨δ,hδ⟩ := GenericDerivation.extend (H := F) D
  change ∀ a, δ (j (π a)) = j (π (D a)) at hδ
  let I (r : R) := multipliers j (δ (j r))
  have each (r : R) : ∃ n : ℕ, g ^ n ∈ I r := by
    change g ∈ (I r).radical
    rw [Ideal.radical_eq_sInf,Submodule.mem_sInf]
    change ∀ p : Ideal R, p ∈ {J : Ideal R | I r ≤ J ∧ J.IsPrime} → g ∈ p
    intro p hp
    have h : I r ≤ p ∧ p.IsPrime := hp
    by_contra hn
    obtain ⟨a,b,hb,ha⟩ := away p h.2 hn r
    apply hb
    apply h.1
    refine ⟨π (D a) - r * π (D b),?_⟩
    have e := hδ a
    rw [ha,map_mul,δ.leibniz,smul_eq_mul,smul_eq_mul,hδ b] at e
    rw [map_sub,map_mul,← e,add_sub_cancel_right]
  have finite : Algebra.FiniteType A R := ft
  obtain ⟨s,hs⟩ := finite.out
  have common (t : Finset R) : ∃ n : ℕ, ∀ r ∈ t, g ^ n ∈ I r := by
    induction t using Finset.induction_on with
    | empty => exact ⟨0,by simp⟩
    | @insert a t _ ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨m,hm⟩ := each a
      refine ⟨m+n,?_⟩
      intro r hr
      rw [pow_add]
      rcases Finset.mem_insert.mp hr with rfl|hr
      · exact (I _).mul_mem_right _ hm
      · exact (I _).mul_mem_left _ (hn _ hr)
  obtain ⟨n,hn⟩ := common s
  let Δ := j (g ^ n) • δ
  have eval (r : R) : Δ (j r) = j (g ^ n) * δ (j r) := rfl
  have base (a : A) : Δ (j (π a)) = j (g ^ n * π (D a)) := by
    rw [eval,hδ,map_mul]
  let S : Subalgebra A R := {
    carrier := {r | ∃ y, j y = Δ (j r)}
    zero_mem' := ⟨0,by rw [map_zero,map_zero]⟩
    one_mem' := ⟨0,by rw [map_zero,map_one,Δ.map_one_eq_zero]⟩
    add_mem' := by
      rintro r t ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨u+v,by rw [map_add,hu,hv,map_add,map_add]⟩
    mul_mem' := by
      rintro r t ⟨u,hu⟩ ⟨v,hv⟩
      exact ⟨r*v+t*u,by rw [map_add,map_mul,map_mul,hu,hv,map_mul,Δ.leibniz,
        smul_eq_mul,smul_eq_mul]⟩
    algebraMap_mem' := fun a => ⟨_,(base a).symm⟩ }
  have le : Algebra.adjoin A (s : Set R) ≤ S := by
    apply Algebra.adjoin_le
    exact fun r hr => hn r hr
  have allreg (r : R) : ∃ y, j y = Δ (j r) := by
    have mem : r ∈ Algebra.adjoin A (s : Set R) := by rw [hs]; trivial
    exact le mem
  choose d hd using allreg
  let l : R →ₗ[K] R := {
    toFun := d
    map_add' := by
      intro r t
      apply hj
      rw [hd,map_add,map_add,map_add,hd,hd]
    map_smul' := by
      intro k r
      change d (k • r) = k • d r
      apply hj
      have es (y : R) : j (k • y) = k • j y := by
        rw [Algebra.smul_def, map_mul, Algebra.smul_def] <;> rfl
      rw [hd,es,es,hd,Δ.map_smul] }
  have leib (r t : R) : l (r*t) = r • l t + t • l r := by
    change d (r*t) = r * d t + t * d r
    apply hj
    rw [hd,map_mul,Δ.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hd,hd]
  exact ⟨n,Derivation.mk' l leib,fun a => hj ((hd (π a)).trans (base a))⟩

end QHD.StacksBridge.TangentLift
