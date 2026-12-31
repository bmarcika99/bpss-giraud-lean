import QHD.StacksBridge.ComponentCohomology

/-!
# Two Euler characteristic changes on compact surfaces

For a quotient supported at the singular point, use the actual long
exact cohomology sequence. For a resolution the Leray edge maps and
their exactness are input. In both calculations the local term is
proved finite from its position in the sequence.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace QHD.StacksBridge
open QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {K : Type u} [Field K] {Y Z : Scheme.{u}}
variable (p : Y ⟶ Spec (.of K)) (q : Z ⟶ Spec (.of K))

abbrev surfaceH (n : ℕ) (F : Y.Modules) := fieldH (RingHom.id K) p n F

def SurfaceFinite (F : Y.Modules) : Prop :=
  finite01 (RingHom.id K) p F ∧ FiniteDimensional K (surfaceH p 2 F)

def surfaceEuler (F : Y.Modules) : ℤ :=
  fieldEuler (RingHom.id K) p F + hDim (RingHom.id K) p 2 F

/-- U is the specialization of the relative tangent sheaf and V is the
central tangent sheaf. The two vanishings are the only support properties
used for the quotient Q. -/
structure PointQuotient (U V Q : Y.Modules) where
  seq : NormalSequence U V Q
  one : Subsingleton (surfaceH p 1 Q)
  two : Subsingleton (surfaceH p 2 Q)

/-- The upper edge of Leray for a modification with a single exceptional
fibre. H is the local first cohomology, over the same coefficient field. -/
structure LerayEdge (V : Y.Modules) (W : Z.Modules) (H : ModuleCat.{u} K) where
  degreeZero : surfaceH p 0 V ≃ₗ[K] surfaceH q 0 W
  a : surfaceH p 1 V →ₗ[K] surfaceH q 1 W
  b : surfaceH q 1 W →ₗ[K] H
  d : H →ₗ[K] surfaceH p 2 V
  c : surfaceH p 2 V →ₗ[K] surfaceH q 2 W
  inj : Function.Injective a
  ab : ExactAt a b
  bd : ExactAt b d
  dc : ExactAt d c
  surj : Function.Surjective c

variable {p q} {U V Q : Y.Modules} {W : Z.Modules} {H : ModuleCat.{u} K}

theorem PointQuotient.degreeTwo (D : PointQuotient p U V Q) :
    Function.Bijective (fieldMap (RingHom.id K) p 2 D.seq.normal) := by
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C.ShortExact := D.seq.exactness
  constructor
  · intro x y h
    have hz : fieldMap (RingHom.id K) p 2 C.f (x-y) = 0 := by
      rw [map_sub]
      exact sub_eq_zero.mpr h
    obtain ⟨z,hz'⟩ := (cycle_cohomology_exact_δ₂ p C he 1 (x-y)).mp hz
    have h0 : z = 0 := D.one.elim _ _
    rw [h0,map_zero] at hz'
    exact sub_eq_zero.mp hz'.symm
  · intro x
    have hz : fieldMap (RingHom.id K) p 2 C.g x = 0 := D.two.elim _ _
    exact (cycle_cohomology_exact_map p C he 2 x).mp hz

theorem PointQuotient.euler (D : PointQuotient p U V Q)
    (hu : SurfaceFinite p U) (hv : SurfaceFinite p V) :
    FiniteDimensional K (surfaceH p 0 Q) ∧
      surfaceEuler p V = surfaceEuler p U + Module.finrank K (surfaceH p 0 Q) := by
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C.ShortExact := D.seq.exactness
  letI : FiniteDimensional K (surfaceH p 0 V) := hv.1.1
  letI : FiniteDimensional K (surfaceH p 1 U) := hu.1.2
  have h₀ : FiniteDimensional K (surfaceH p 0 Q) :=
    finite_middle (field_exact_left (RingHom.id K) p C he)
  letI : Subsingleton (surfaceH p 1 Q) := D.one
  letI : Finite (surfaceH p 1 Q) := Finite.of_subsingleton
  have hq : finite01 (RingHom.id K) p Q := ⟨h₀,inferInstance⟩
  have hs : Function.Surjective (fieldMap (RingHom.id K) p 1 C.g) :=
    fun _ => ⟨0,D.one.elim _ _⟩
  have h : fieldEuler (RingHom.id K) p V =
      fieldEuler (RingHom.id K) p U + fieldEuler (RingHom.id K) p Q :=
    (field_dimensions (RingHom.id K) p C he hu.1 hv.1 hq hs).1
  have h₁ : hDim (RingHom.id K) p 1 Q = 0 :=
    Module.finrank_zero_iff.mpr D.one
  have h₂ : hDim (RingHom.id K) p 2 U = hDim (RingHom.id K) p 2 V :=
    (LinearEquiv.ofBijective _ D.degreeTwo).finrank_eq
  refine ⟨h₀,?_⟩
  change surfaceEuler p V = surfaceEuler p U + (hDim (RingHom.id K) p 0 Q : ℤ)
  unfold surfaceEuler
  rw [h, h₂]
  unfold fieldEuler
  rw [h₁, Int.ofNat_zero]
  ring

theorem LerayEdge.euler (E : LerayEdge p q V W H)
    (hv : SurfaceFinite p V) (hw : SurfaceFinite q W) :
    FiniteDimensional K H ∧ surfaceEuler p V = surfaceEuler q W + Module.finrank K H := by
  letI : FiniteDimensional K (surfaceH p 1 V) := hv.1.2
  letI : FiniteDimensional K (surfaceH q 1 W) := hw.1.2
  letI : FiniteDimensional K (surfaceH p 2 V) := hv.2
  letI : FiniteDimensional K H := finite_middle E.bd
  have h₀ := E.degreeZero.finrank_eq
  have h₁ := exactAt_rank_add E.ab
  have h₂ := exactAt_rank_add E.bd
  have h₃ := exactAt_rank_add E.dc
  rw [range_dim_of_injective E.a E.inj] at h₁
  rw [range_dim_of_surjective E.c E.surj] at h₃
  -- Keep the arithmetic separate from the presentations of the
  -- cohomology modules and their restricted scalar actions.
  have arithmetic (v₀ w₀ v₁ w₁ v₂ w₂ h rb rd : ℕ)
      (a₀ : v₀ = w₀) (a₁ : v₁ + rb = w₁)
      (a₂ : rb + rd = h) (a₃ : rd + w₂ = v₂) :
      (v₀ : ℤ) - v₁ + v₂ = (w₀ : ℤ) - w₁ + w₂ + h := by
    omega
  refine ⟨inferInstance,?_⟩
  exact arithmetic
    (hDim (RingHom.id K) p 0 V) (hDim (RingHom.id K) q 0 W)
    (hDim (RingHom.id K) p 1 V) (hDim (RingHom.id K) q 1 W)
    (hDim (RingHom.id K) p 2 V) (hDim (RingHom.id K) q 2 W)
    (Module.finrank K H) (Module.finrank K (LinearMap.range E.b))
    (Module.finrank K (LinearMap.range E.d)) h₀ h₁ h₂ h₃

end QHD.StacksBridge

#print axioms QHD.StacksBridge.PointQuotient.degreeTwo
#print axioms QHD.StacksBridge.PointQuotient.euler
#print axioms QHD.StacksBridge.LerayEdge.euler
