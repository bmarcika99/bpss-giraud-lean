import QHD.Deformation.LocalDefect

/-! # Changing the coefficient ring of the tangent calculation

The parameter base can be a localization of K[X]. Killing the single
parameter then suffices for a K-derivation to be relative over the base.
-/

noncomputable section

universe u

namespace QHD.Deformation

set_option backward.isDefEq.respectTransparency.types false

variable {K R T : Type u} [Field K] [CommRing R] [CommRing T]
  [Algebra K T] [Algebra R T]

def overConstants (d : Derivation K T T) (h : ∀ r : R, d (algebraMap R T r) = 0) :
    Derivation R T T := by
  let l : T →ₗ[R] T :=
    { toFun := d
      map_add' := d.map_add
      map_smul' := by
        intro r b
        change d (r • b) = r • d b
        simp only [Algebra.smul_def (R := R) (A := T), Derivation.leibniz, h,
            smul_eq_mul, mul_zero, add_zero] }
  exact Derivation.mk' l d.leibniz

/-- The coefficient isomorphism does not change any values. -/
def changeConstants (K R T : Type u) [Field K] [CommRing R] [CommRing T]
    [Algebra K T] [Algebra R T] (j : K →+* R) (onto : Function.Surjective j)
    (comm : ∀ k, algebraMap R T (j k) = algebraMap K T k) :
    Derivation K T T ≃ₗ[T] Derivation R T T where
  toFun d := overConstants d (by
    intro r
    obtain ⟨k,rfl⟩ := onto r
    rw [comm,d.map_algebraMap])
  invFun d := by
    let l : T →ₗ[K] T :=
      { toFun := d
        map_add' := d.map_add
        map_smul' := by
          intro k b
          change d (k • b) = k • d b
          simp only [Algebra.smul_def (R := K) (A := T), ← comm, Derivation.leibniz,
            d.map_algebraMap, smul_eq_mul, mul_zero, add_zero] }
    exact Derivation.mk' l d.leibniz
  left_inv _ := Derivation.ext fun _ => rfl
  right_inv _ := Derivation.ext fun _ => rfl
  map_add' _ _ := Derivation.ext fun _ => rfl
  map_smul' _ _ := Derivation.ext fun _ => rfl

variable [Algebra K R] [Algebra (Polynomial K) R] [IsScalarTower K (Polynomial K) R]
    [IsScalarTower K R T] (H : Submonoid (Polynomial K)) [IsLocalization H R]

include H in
theorem kills_base (d : Derivation K T T)
    (hd : d (algebraMap R T (algebraMap (Polynomial K) R Polynomial.X)) = 0) :
    ∀ r : R, d (algebraMap R T r) = 0 := by
  let j := (IsScalarTower.toAlgHom K R T).comp (IsScalarTower.toAlgHom K (Polynomial K) R)
  have he : j = Polynomial.aeval (j Polynomial.X) := by
    apply Polynomial.algHom_ext
    simp
  have hp (f : Polynomial K) :
      d (algebraMap R T (algebraMap (Polynomial K) R f)) = 0 := by
    change d (j f) = 0
    have hz : d (j Polynomial.X) = 0 := hd
    rw [he,Derivation.map_aeval,hz,smul_zero]
  intro r
  obtain ⟨⟨f,s⟩,hs⟩ := IsLocalization.surj H r
  change r * algebraMap (Polynomial K) R s.val = algebraMap (Polynomial K) R f at hs
  have h := hp f
  rw [← hs,map_mul,Derivation.leibniz,hp,smul_zero,zero_add,smul_eq_mul] at h
  have hu := (IsLocalization.map_units R s).map (algebraMap R T)
  exact hu.mul_right_inj.mp (h.trans (mul_zero _).symm)

include H in
theorem relative_iff_vertical {C : Type u} [CommRing C] [Algebra K C]
    (q : T →ₐ[K] C) (onto : Function.Surjective q) (d : Derivation K C C) :
    d ∈ verticalSubmodule onto (algebraMap R T (algebraMap (Polynomial K) R Polynomial.X)) ↔
      ∃ D : Derivation R T T, ∀ b, d (q b) = q (D b) := by
  constructor
  · rintro ⟨D,hD,red⟩
    exact ⟨overConstants D (kills_base H D hD),red⟩
  · rintro ⟨D,red⟩
    exact ⟨D.restrictScalars K,D.map_algebraMap _,red⟩

end QHD.Deformation
