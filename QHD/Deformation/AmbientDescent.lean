import Mathlib

/-! Descent of a corrected ambient vector field. The conormal module
is used via the evaluations of its dual on relations. The two evaluation
formulas specify the meaning of the Jacobian and of the base direction. -/

noncomputable section

namespace QHD.Deformation

variable {K P R : Type*} [Field K] [CommRing P] [CommRing R] [Algebra K P] [Algebra K R]
variable {U V : Type*} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]

structure AmbientField (π : P →ₐ[K] R) where
  op : P →ₗ[K] R
  product : ∀ a b, op (a * b) = π a * op b + π b * op a

/-- A surjective presentation P → R, a lift of the parameter,
a base vector field and the action of relative ambient fields.
The evaluator need only be specified on the defining ideal. -/
structure AmbientPresentation (P : Type*) [CommRing P] [Algebra K P]
    (t : R) (J : U →ₗ[K] V) (w : V) where
  π : P →ₐ[K] R
  onto : Function.Surjective π
  τ : P
  parameter : π τ = t
  base : AmbientField π
  vertical : U → AmbientField π
  baseValue : base.op τ = 1
  verticalValue : ∀ x, (vertical x).op τ = 0
  eval : V → LinearMap.ker π.toLinearMap → R
  alongBase : ∀ a, eval w a = base.op a.val
  jacobian : ∀ x a, eval (J x) a = (vertical x).op a.val

variable {t : R} {J : U →ₗ[K] V} {w : V}

theorem AmbientPresentation.descend (A : AmbientPresentation P t J w)
    (x : U) (hx : J x = w) : ∃ D : Derivation K R R, D t = 1 := by
  let v := A.base.op - (A.vertical x).op
  let q := A.π.toLinearMap
  have hs : Function.Surjective q := A.onto
  have hk : LinearMap.ker q ≤ LinearMap.ker v := by
    intro a ha
    let r : LinearMap.ker A.π.toLinearMap := ⟨a,ha⟩
    apply LinearMap.mem_ker.mpr
    change A.base.op r.val - (A.vertical x).op r.val = 0
    rw [← A.alongBase r, ← A.jacobian x r, hx, sub_self]
  let d : R →ₗ[K] R := (LinearMap.liftOfSurjective (f := q) hs) ⟨v,hk⟩
  have hd : ∀ a, d (A.π a) = v a :=
    fun a => LinearMap.equivOfSurjective_apply (f := q) hs hk (m := a)
  have hprod : ∀ a b, d (a * b) = a • d b + b • d a := by
    intro a b
    obtain ⟨u,rfl⟩ := A.onto a
    obtain ⟨z,rfl⟩ := A.onto b
    rw [← map_mul, hd, hd, hd, smul_eq_mul, smul_eq_mul]
    simp only [v, LinearMap.sub_apply, A.base.product, (A.vertical x).product]
    ring
  refine ⟨Derivation.mk' d hprod, ?_⟩
  change d t = 1
  rw [← A.parameter, hd]
  exact (show A.base.op A.τ - (A.vertical x).op A.τ = 1 by
    rw [A.baseValue, A.verticalValue, sub_zero])

end QHD.Deformation

#print axioms QHD.Deformation.AmbientPresentation.descend
