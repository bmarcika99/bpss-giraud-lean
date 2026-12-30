import QHD.Log.PowerConnection
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RingTheory.Kaehler.Basic

/-! Recover the rational derivations, chain rule and commutation from
a two-element basis of the module of Kähler differentials. -/

noncomputable section

namespace QHD.Log

structure Coordinates (K F : Type*) [Field K] [Field F] [Algebra K F] where
  ξ : F
  η : F
  dual : KaehlerDifferential K F ≃ₗ[F] F × F
  dξ : dual (KaehlerDifferential.D K F ξ) = (1,0)
  dη : dual (KaehlerDifferential.D K F η) = (0,1)

namespace Coordinates

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (C : Coordinates K F)

def D : Derivation K F F :=
  ((LinearMap.fst F F F).comp C.dual.toLinearMap).compDer (KaehlerDifferential.D K F)

def E : Derivation K F F :=
  ((LinearMap.snd F F F).comp C.dual.toLinearMap).compDer (KaehlerDifferential.D K F)

theorem coords (a : F) :
    C.dual (KaehlerDifferential.D K F a) = (C.D a,C.E a) := by
  apply Prod.ext <;> rfl

theorem chain (X : Derivation K F F) (a : F) :
    X a = X C.ξ * C.D a + X C.η * C.E a := by
  have h : KaehlerDifferential.D K F a =
      C.D a • KaehlerDifferential.D K F C.ξ + C.E a • KaehlerDifferential.D K F C.η := by
    apply C.dual.injective
    rw [map_add,map_smul,map_smul,C.dξ,C.dη,C.coords]
    apply Prod.ext <;> simp
  have e := congrArg X.liftKaehlerDifferential h
  simp only [map_add,map_smul,Derivation.liftKaehlerDifferential_comp_D,smul_eq_mul] at e
  rw [e,mul_comm (C.D a),mul_comm (C.E a)]

theorem commute (a : F) : C.D (C.E a) = C.E (C.D a) := by
  have u := (C.coords C.ξ).symm.trans C.dξ
  have v := (C.coords C.η).symm.trans C.dη
  have h := C.chain ⁅C.D,C.E⁆ a
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj u
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj v
  apply sub_eq_zero.mp
  simpa only [Derivation.commutator_apply,h₁,h₂,h₃,h₄,Derivation.map_one_eq_zero,
    map_zero,sub_self,zero_mul,add_zero] using h

def plane (n : ℕ) (hn : (n : F) ≠ 0) (f : F) (hf : f ≠ 0) : Plane K F where
  ξ := C.ξ
  η := C.η
  D := C.D
  E := C.E
  dual := C.chain
  commute := C.commute
  n := n
  hn := hn
  f := f
  hf := hf

end Coordinates
end QHD.Log

#print axioms QHD.Log.Coordinates.chain
#print axioms QHD.Log.Coordinates.commute
#print axioms QHD.Log.Coordinates.plane
