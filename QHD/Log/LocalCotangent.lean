import QHD.Log.PrimitiveMinors
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic

/-! # Constructing regular parameters in the function field

The inverse of a primitive two by two minor has entries in the local
ring. The two normalized rational derivations therefore preserve that
ring. The original rational coordinates are used only for the dimension
of the space of differentials.
-/

noncomputable section

universe u v w

namespace QHD.Log.Divisorial
open QHD.Numerical QHD.Log.Volume

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 240000

variable {K R : Type u} [Field K] [CommRing R]
    {H : Type w} [Field H] [Algebra K H] {j : R →+* H}

structure AtPrime (j : R →+* H) (p : Ideal R) (S : Subalgebra K H) : Prop where
  regular : ∀ a, j a ∈ S
  units : ∀ a, ((j a) ≠ 0 ∧ (j a)⁻¹ ∈ S) ↔ a ∉ p
  fractions : ∀ z ∈ S, ∃ a b : R, b ∉ p ∧ j a = z * j b

theorem coordinates_of_dual (c : Coordinates K H) (x y : H)
    (D E : Derivation K H H) (dx : D x = 1) (dy : D y = 0)
    (ex : E x = 0) (ey : E y = 1) :
    ∃ b : Coordinates K H, b.ξ = x ∧ b.η = y ∧
      (∀ z, b.D z = D z) ∧ (∀ z, b.E z = E z) := by
  let f := D.liftKaehlerDifferential.prod E.liftKaehlerDifferential
  let d := KaehlerDifferential.D K H
  have act (z : H) : f (d z) = (D z,E z) := by
    change (D.liftKaehlerDifferential (KaehlerDifferential.D K H z),
      E.liftKaehlerDifferential (KaehlerDifferential.D K H z)) = _
    rw [Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D]
  have hx : f (d x) = (1,0) := by rw [act,dx,ex]
  have hy : f (d y) = (0,1) := by rw [act,dy,ey]
  have onto : Function.Surjective f := by
    rintro ⟨a,b⟩
    refine ⟨a • d x + b • d y,?_⟩
    rw [map_add,map_smul,map_smul,hx,hy]
    apply Prod.ext <;> simp
  have inj : Function.Injective f := by
    let g : (H × H) →ₗ[H] H × H := f.comp c.dual.symm.toLinearMap
    have hg : Function.Surjective g := onto.comp c.dual.symm.surjective
    have hi : Function.Injective g := LinearMap.injective_iff_surjective.mpr hg
    intro u v h
    apply c.dual.injective
    apply hi
    change f (c.dual.symm (c.dual u)) = f (c.dual.symm (c.dual v))
    rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply,h]
  let b : Coordinates K H := ⟨x,y,LinearEquiv.ofBijective f ⟨inj,onto⟩,hx,hy⟩
  refine ⟨b,rfl,rfl,?_,?_⟩
  · intro z
    exact congrArg Prod.fst (act z)
  · intro z
    exact congrArg Prod.snd (act z)

namespace AtPrime

variable {p : Ideal R} {S : Subalgebra K H} (A : AtPrime j p S)

include A in
theorem preserves (δ : Derivation K H H) (reg : ∀ t, δ (j t) ∈ S)
    (z : H) (hz : z ∈ S) : δ z ∈ S := by
  obtain ⟨s,t,ht,e⟩ := A.fractions z hz
  obtain ⟨nt,inv⟩ := (A.units t).mpr ht
  have eq : δ z = (δ (j s) - z * δ (j t)) * (j t)⁻¹ := by
    rw [e,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    field_simp [nt] <;> ring
  rw [eq]
  exact S.mul_mem (S.sub_mem (reg s) (S.mul_mem hz (reg t))) inv

variable [Algebra K R] [IsDomain R] (fr : letI := j.toAlgebra; IsFractionRing R H)
    (base : ∀ k, j (algebraMap K R k) = algebraMap K H k)
    (c : Coordinates K H)

include A fr base c in
theorem parameters (v w : Derivation K R R) (a b : R) (h : det v w a b ∉ p) :
    ∃ t : Parameters K H, t.ring = S ∧ t.basis.ξ = j a ∧ t.basis.η = j b := by
  letI : Algebra R H := j.toAlgebra
  letI : IsFractionRing R H := fr
  letI : IsScalarTower K R H := IsScalarTower.of_algebraMap_eq fun k => (base k).symm
  obtain ⟨V,hV⟩ := GenericDerivation.extend (H := H) v
  obtain ⟨W,hW⟩ := GenericDerivation.extend (H := H) w
  have ev (s : R) : V (j s) = j (v s) := hV s
  have ew (s : R) : W (j s) = j (w s) := hW s
  let r := j (det v w a b)
  have er : r = V (j a) * W (j b) - W (j a) * V (j b) := by
    unfold r det
    rw [ev,ew,ew,ev,map_sub,map_mul,map_mul]
  have nr : r ≠ 0 := ((A.units _).mpr h).1
  have ir : r⁻¹ ∈ S := ((A.units _).mpr h).2
  let D := r⁻¹ • (W (j b) • V - V (j b) • W)
  let E := r⁻¹ • (V (j a) • W - W (j a) • V)
  have d (z : H) : D z = r⁻¹ * (W (j b) * V z - V (j b) * W z) := rfl
  have e (z : H) : E z = r⁻¹ * (V (j a) * W z - W (j a) * V z) := rfl
  have dx : D (j a) = 1 := by
    rw [d,mul_comm (W (j b)),mul_comm (V (j b)),← er,inv_mul_cancel₀ nr]
  have dy : D (j b) = 0 := by rw [d]; ring
  have ex : E (j a) = 0 := by rw [e]; ring
  have ey : E (j b) = 1 := by rw [e,← er,inv_mul_cancel₀ nr]
  obtain ⟨g,gx,gy,gD,gE⟩ := coordinates_of_dual c _ _ D E dx dy ex ey
  have rv (z : R) : V (j z) ∈ S := by rw [ev]; exact A.regular _
  have rw' (z : R) : W (j z) ∈ S := by rw [ew]; exact A.regular _
  have rd (z : R) : D (j z) ∈ S := by
    rw [d]
    exact S.mul_mem ir (S.sub_mem (S.mul_mem (rw' b) (rv z)) (S.mul_mem (rv b) (rw' z)))
  have re (z : R) : E (j z) ∈ S := by
    rw [e]
    exact S.mul_mem ir (S.sub_mem (S.mul_mem (rv a) (rw' z)) (S.mul_mem (rw' a) (rv z)))
  refine ⟨⟨g,S,?_,?_,?_,?_⟩,rfl,gx,gy⟩
  · rw [gx]; exact A.regular _
  · rw [gy]; exact A.regular _
  · intro z hz
    rw [gD]
    exact A.preserves D rd z hz
  · intro z hz
    rw [gE]
    exact A.preserves E re z hz

variable [NeZero (2 : K)] [p.IsPrime] [Module.Finite R (KaehlerDifferential K R)]
    [Module.Projective R (KaehlerDifferential K R)]

include A fr base c in
theorem ordinary : ∃ t : Parameters K H, t.ring = S := by
  obtain ⟨v,w,a,b,h⟩ := primitive fr base c p (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨t,ht,_⟩ := A.parameters fr base c v w a b h
  exact ⟨t,ht⟩

include A fr base c in
theorem exceptional {a : R} (h : ∃ δ : Derivation K R R, δ a ∉ p) :
    ∃ t : Parameters K H, t.ring = S ∧ t.basis.ξ = j a := by
  obtain ⟨δ,hδ⟩ := h
  obtain ⟨v,w,y,z,hy⟩ := primitive fr base c p (Ideal.IsPrime.ne_top inferInstance)
  obtain ⟨u,t,b,hb⟩ := prescribed p δ hδ v w y z hy
  obtain ⟨g,hg,hx,_⟩ := A.parameters fr base c u t a b hb
  exact ⟨g,hg,hx⟩

end AtPrime
end QHD.Log.Divisorial
