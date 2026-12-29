import QHD.Geometry.FlagCech
import QHD.StacksBridge.ResolutionCycles

/-! # The Čech presentation on an exceptional cycle

The input concerns only ordinary twists on the surface. The maps to
cohomology on finite cycles and their exactness are constructed here.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v
namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {U V : CycleFlag ι K}

/-- q is the ordinary Čech boundary on the two-open cover at W.
At higher twists only surjectivity and naturality are required. -/
structure AmbientCech (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (δ : FlagMap U V) where
  q : V.space →ₗ[K] fieldH ρ f 1 (twisted E F W)
  exactq : Function.Exact δ.map q
  onto : Function.Surjective q
  deeper : ∀ D, 0 ≤ D →
    ∃ b : (V.cut D) →ₗ[K] fieldH ρ f 1
        (cycleTwist (integralCycleIdeal E D) (twisted E F W)),
      Function.Surjective b ∧ ∀ x : V.cut D,
        fieldMap ρ f 1 (cycleTwistι (integralCycleIdeal E D) (twisted E F W)) (b x) = q x

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {F : X.Modules} {W D : ICycle ι} {δ : FlagMap U V}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [F.IsCoherent]

theorem AmbientCech.on_cycle (C : AmbientCech ρ f E F W δ) (r : ExceptionalFamily f E)
    (h : 0 ≤ D) :
    ∃ b : V.piece D →ₗ[K] fieldH ρ f 1 (onCycle E F W D),
      Function.Exact (δ.reduce h) b ∧ Function.Surjective b := by
  let T := idealPowerQuotientShortComplex (integralCycleIdeal E D) 1 (twisted E F W)
  have ex : Function.Exact (fieldMap ρ f 1 T.f) (fieldMap ρ f 1 T.g) :=
    LinearMap.exact_iff.mpr
      (field_exact ρ f T (idealPowerQuotientShortComplex_shortExact _ _ _) 1).symm
  obtain ⟨b,hb,comm⟩ := C.deeper D h
  have eq (y : fieldH ρ f 1 (twisted E F W)) :
      fieldMap ρ f 1 T.g y = 0 ↔ ∃ z ∈ V.cut D, C.q z = y := by
    rw [ex y]
    constructor
    · rintro ⟨x,rfl⟩
      obtain ⟨z,rfl⟩ := hb x
      exact ⟨z,z.property,(comm z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨b ⟨z,hz⟩,comm ⟨z,hz⟩⟩
  obtain ⟨q,e,s,_⟩ := δ.descend h C.q C.exactq C.onto (fieldMap ρ f 1 T.g)
    (restriction_surjective ρ f E F r W D) eq
  exact ⟨q,e,s⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.AmbientCech.on_cycle
