import QHD.Log.CanonicalOrder
import QHD.StacksBridge.ExceptionalEquations

/-! # Constructing the atlas from a pluricanonical divisor

The only condition on the rational power is imposed on the module of
ordinary two-forms at codimension one. In particular it uses neither
a local parameter pair nor a logarithmic trivialization.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.CodimOne
open QHD.Numerical QHD.Log QHD.Log.Divisorial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000

abbrev Ordinary {X : Scheme.{u}} {ι : Type v} (E : ι → X.IdealSheafData) :=
  {x : X // ringKrullDim (X.presheaf.stalk x) = 1 ∧ ∀ i, x ∉ (E i).support}

theorem covers_point {X : Scheme.{u}} (V : Cover X) (x : X) : x ∈ V.U ∨ x ∈ V.V := by
  change x ∈ V.U ⊔ V.V
  rw [V.covers]
  trivial

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens}
    [IsProper f] [IsIntegral X] [Algebra ℚ K] [CharZero K] [Algebra K X.functionField]
    {d : PowerData K X.functionField M} {B : ParameterAtlas d}

/-- In the fixed rational volume coordinate, the exponent at Eᵢ is
minus the power times the coefficient of the anticanonical cycle.
See Divisorial.order_eq for the denominator calculation. -/
structure PowerDivisor (D : TangentCharts Y E M V) (h : Coefficients ρ f)
    (d : PowerData K X.functionField M) : Prop where
  exceptional : ∀ i, AtOrder d (ring h (center D i)) (parameter D i)
    (M.logOrder d.extra i - (M.logPower d.extra : ℤ))
  ordinary : ∀ x : Ordinary E, AtOrder d (ring h x.val) 1 0

/-- The properties of the constructed atlas needed for localization. -/
structure Centered (D : TangentCharts Y E M V) (h : Coefficients ρ f)
    (B : ParameterAtlas d) : Prop where
  branch : ∀ i, (B.atlas.branch i).chart.R = ring h (center D i)
  equation : ∀ i, (B.atlas.branch i).chart.x = parameter D i
  location : ∀ C ∈ B.atlas.ordinary, ∃ x : Ordinary E, C.R = ring h x.val
  chart : ∀ x : Ordinary E, ∃ C ∈ B.atlas.ordinary, C.R = ring h x.val

variable (D : TangentCharts Y E M V) (h : Coefficients ρ f)
variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]

theorem parameters_at (c : Coordinates K X.functionField) (U : X.affineOpens)
    (x : U.val) : ∃ t : Parameters K X.functionField, t.ring = ring h x.val := by
  letI : Nonempty U.val := ⟨x⟩
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  have base : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base U.property
  letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
  letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
  have sc : ∀ k, generic X U.val (algebraMap K Γ(X,U.val) k) =
      algebraMap K X.functionField k := constants h U.val
  exact (atPoint h U.property x).ordinary (generic_fraction U.property) sc c

theorem ordinary_parameters (V : Cover X) (c : Coordinates K X.functionField)
    (x : X) : ∃ t : Parameters K X.functionField, t.ring = ring h x := by
  rcases covers_point V x with hx|hx
  · exact parameters_at h c (firstOpen V) ⟨x,hx⟩
  · exact parameters_at h c (secondOpen V) ⟨x,hx⟩

variable [(structureModule X).IsCoherent]

theorem exceptional_parameters (snc : D.transverse) (c : Coordinates K X.functionField)
    (i : ι) : ∃ t : Parameters K X.functionField,
      t.ring = ring h (center D i) ∧ t.basis.ξ = parameter D i := by
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : ((E i).ideal (firstOpen V)).IsPrime := (first_centers D).isPrime i
  have base : OverBase ρ f V.U := sectionAlgebra_overBase ρ f V.U
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base V.affineU
  letI : Module.Finite Γ(X,V.U) (KaehlerDifferential K Γ(X,V.U)) := hf
  letI : Module.Projective Γ(X,V.U) (KaehlerDifferential K Γ(X,V.U)) := hp
  have sc : ∀ k, generic X V.U (algebraMap K Γ(X,V.U) k) =
      algebraMap K X.functionField k := constants h V.U
  exact (at_center D h (first_centers D) i).exceptional
    (generic_fraction V.affineU) sc c (primitive_equation D snc i)

theorem atlas (snc : D.transverse) (divisor : PowerDivisor D h d) :
    ∃ B : ParameterAtlas d, Centered D h B := by
  classical
  choose e he hx using exceptional_parameters D h snc d.coordinates
  choose o ho using fun x : Ordinary E => ordinary_parameters h V d.coordinates x.val
  have reg (b : Parameters K X.functionField) (hb : b ∈ Set.range o) :
      b.ResidualUnit d.plane (b.basis.jac d.plane) 1 0 := by
    obtain ⟨x,rfl⟩ := hb
    apply ordinary_unit
    rw [ho]
    exact divisor.ordinary x
  let B : ParameterAtlas d := {
    exceptional := e
    nonunit := by
      intro i
      rw [he,hx]
      exact parameter_nonunit D h snc i
    units := by
      intro i
      apply exceptional_unit
      rw [he,hx]
      exact divisor.exceptional i
    other := Set.range o
    regular := reg }
  refine ⟨B,fun i => he i,fun i => hx i,?_,?_⟩
  · intro C hC
    obtain ⟨b,rfl⟩ := hC
    obtain ⟨x,ex⟩ : ∃ x : Ordinary E, o x = b.val := b.property
    refine ⟨x,?_⟩
    change b.val.ring = ring h x.val
    rw [← ex,ho]
  · intro x
    let b : B.other := ⟨o x,⟨x,rfl⟩⟩
    exact ⟨b.val.ordinary d.plane (B.regular _ b.property),⟨b,rfl⟩,ho x⟩

end QHD.StacksBridge.OpenCech.CodimOne
