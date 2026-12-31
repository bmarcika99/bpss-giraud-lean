import QHD.Deformation.RelativeVolume

/-!
# Testing relations of Kähler differentials against relative volumes

For fixed y,z, x ↦ (p ↦ T(p,x,y,z)) is a derivation into the K-dual
of B with B acting by precomposition with multiplication. This step is
needed because the functional T itself takes values in K, which has
no preferred B-module structure.
-/

noncomputable section

namespace QHD.Deformation

variable {K B : Type*} [Field K] [CommRing B] [Algebra K B]

namespace VolumeDual

/-- Separate type for the action on the argument of a functional. -/
def Space (K B : Type*) [Field K] [CommRing B] [Algebra K B] := B →ₗ[K] K

instance : AddCommGroup (Space K B) := inferInstanceAs (AddCommGroup (B →ₗ[K] K))
instance : Module K (Space K B) := inferInstanceAs (Module K (B →ₗ[K] K))

def asMap (x : Space K B) : B →ₗ[K] K := x

theorem ext {x y : Space K B} (h : ∀ p, asMap x p = asMap y p) : x = y :=
  show asMap x = asMap y from LinearMap.ext h

def act (a : B) (x : Space K B) : Space K B :=
  show B →ₗ[K] K from
    { toFun := fun p => asMap x (p * a)
      map_add' := by intro p q; rw [add_mul,map_add]
      map_smul' := by
        intro k p
        change asMap x ((k • p) * a) = k • asMap x (p * a)
        rw [smul_mul_assoc,map_smul] }

instance : Module B (Space K B) where
  smul := act
  one_smul x := by
    apply VolumeDual.ext
    intro p
    change asMap x (p * 1) = asMap x p
    rw [mul_one]
  mul_smul a b x := by
    apply VolumeDual.ext
    intro p
    change asMap x (p * (a*b)) = asMap x (p*a*b)
    rw [mul_assoc]
  smul_zero _ := by apply VolumeDual.ext; intro p; rfl
  smul_add _ _ _ := by apply VolumeDual.ext; intro p; rfl
  add_smul a b x := by
    apply VolumeDual.ext
    intro p
    change asMap x (p * (a+b)) = asMap x (p*a) + asMap x (p*b)
    rw [mul_add,map_add]
  zero_smul x := by
    apply VolumeDual.ext
    intro p
    change asMap x (p * 0) = 0
    rw [mul_zero,map_zero]

instance : IsScalarTower K B (Space K B) where
  smul_assoc k a x := by
    apply VolumeDual.ext
    intro p
    change asMap x (p * (k • a)) = k • asMap x (p*a)
    rw [mul_smul_comm,map_smul]

variable {t : B}

def test (T : VolumeTest K t) (y z : B) : Derivation K B (Space K B) := by
  let f : B →ₗ[K] Space K B :=
    { toFun := fun x => (show B →ₗ[K] K from
        { toFun := fun p => T.ev p x y z
          map_add' := fun a b => T.addP a b x y z
          map_smul' := fun k p => T.scale k p x y z })
      map_add' := by
        intro a b
        apply VolumeDual.ext
        intro p
        exact T.addX p a b y z
      map_smul' := by
        intro k x
        apply VolumeDual.ext
        intro p
        change T.ev p (k • x) y z = k * T.ev p x y z
        rw [Algebra.smul_def,T.product,T.constants,add_zero,
          mul_comm p (algebraMap K B k),← Algebra.smul_def,T.scale] }
  refine Derivation.mk' f ?_
  intro a b
  apply ext
  intro p
  exact T.product p a b y z

end VolumeDual

/-- Modulo dt the two differentials du,dv generate after clearing s.
All coefficients and identities are in the original ring. -/
def DifferentialChart (K : Type*) [Field K] {B : Type*} [CommRing B] [Algebra K B]
    (t s u v : B) : Prop :=
  ∀ x : B, ∃ a b c : B,
    s • KaehlerDifferential.D K B x =
      a • KaehlerDifferential.D K B u + b • KaehlerDifferential.D K B v +
      c • KaehlerDifferential.D K B t

variable {t s u v : B}

theorem DifferentialChart.project (h : DifferentialChart K t s u v)
    (T : VolumeTest K t) (x : B) :
    ∃ a b : B, ∀ p y z, T.ev (p*s) x y z =
      T.ev (p*a) u y z + T.ev (p*b) v y z := by
  obtain ⟨a,b,c,hc⟩ := h x
  refine ⟨a,b,?_⟩
  intro p y z
  let d := VolumeDual.test T y z
  have he := congrArg d.liftKaehlerDifferential hc
  simp only [map_add, map_smul, Derivation.liftKaehlerDifferential_comp_D] at he
  have hp := congrArg (fun w => VolumeDual.asMap w p) he
  change T.ev (p*s) x y z = T.ev (p*a) u y z + T.ev (p*b) v y z +
    T.ev (p*c) t y z at hp
  rwa [T.relative,add_zero] at hp

end QHD.Deformation

#print axioms QHD.Deformation.VolumeDual.test
#print axioms QHD.Deformation.DifferentialChart.project
