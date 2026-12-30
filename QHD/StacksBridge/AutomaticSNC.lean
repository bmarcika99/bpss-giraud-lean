import QHD.Algebra.GraphBridge
import QHD.Log.AxisCriterion
import QHD.StacksBridge.DistinctComponents
import QHD.StacksBridge.GenericCoordinates
import QHD.StacksBridge.RestrictedEquations
import QHD.StacksBridge.DifferentialFrames

/-! # Simple normal crossings from the intersection matrix

The degree calculation takes place on the projective lines before
forming the logarithmic kernel. Rank two provides a primitive minor
at every prime. The axis calculation converts it to the required minor
of two prescribed equations, and acyclicity excludes a third branch.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Crossings
open QHD.Numerical QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F : X.Modules}

attribute [local instance] normalSum_qc

variable [IsIntegral X] [IsProper f] [NeZero (2 : K)] [(structureModule X).IsCoherent]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver ρ f).relativeDifferentials 2]

theorem on_chart (D : TangentCharts Y E M V) (i₀ : ι)
    (neg : ∀ i, M.entry i i ≤ -2) (tree : M.supportGraph.IsAcyclic)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (B : Centers E (center D) U) (G : NormalChart Y E U)
    (e : ∀ i, Γ(pLine K,(Y i).j ⁻¹ᵁ U.val) ≃+* Polynomial K)
    (hc : ∀ i c, e i (LineCoordinates.scalar K ((Y i).j ⁻¹ᵁ U.val) c) = Polynomial.C c)
    (deg : ∀ i j, i ≠ j →
      AtInfinity (M.entry i j) ((Y i).readOn U.val (e i) (G.eqn j).x)) :
    letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
    (G.affine D.divisors (Tangent.action ρ f (sectionAlgebra_overBase ρ f U.val))).Transverse := by
  letI : Nonempty U.val := ⟨⟨center D i₀, B.mem i₀⟩⟩
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  letI := fieldAlgebra ρ f
  have h := fieldAlgebra_coefficients ρ f
  have base : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  letI := Tangent.cotangent_qc (resolutionOver ρ f)
  let axes : ∀ i, AffineAxis K (G.eqn i).x := fun i =>
    { proj := (Y i).polynomialMap U.val base (e i) (hc i)
      kernel t := ((Y i).readOn_kernel (D.divisors.ideal i) U (e i) t).trans ((G.eqn i).ideal t)
      z := Classical.choose ((Y i).readOn_onto U (e i) Polynomial.X)
      coord := Classical.choose_spec ((Y i).readOn_onto U (e i) Polynomial.X) }
  refine AffineNormal.transverse_of_axes (G.affine D.divisors (Tangent.action ρ f base)) M
    (M.leafPeelable_of_support_acyclic tree) simple axes ?_
    (Tangent.action_bijective ρ f base U.property).surjective ?_
  · intro i j ne
    refine ⟨?_, deg i j ne⟩
    exact fun hz => separated D neg B G ne
      (((Y i).readOn_kernel (D.divisors.ideal i) U (e i) _).mp hz)
  · obtain ⟨c⟩ := Pluri.generic_coordinates h U
    obtain ⟨hf, hp⟩ := Tangent.finite_projective ρ f base U.property
    letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
    letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
    have sc : ∀ k, generic X U.val (algebraMap K Γ(X,U.val) k) =
        algebraMap K X.functionField k := constants h U.val
    exact Divisorial.primitive (j := generic X U.val) (generic_fraction U.property) sc c

theorem transverse (D : TangentCharts Y E M V) (i₀ : ι)
    (neg : ∀ i, M.entry i i ≤ -2) (tree : M.supportGraph.IsAcyclic)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) : D.transverse := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra ρ f V.over
  change D.ambient.SNC
  constructor
  · exact on_chart D i₀ neg tree simple (first_centers D) D.ambient.first
      (fun i => (D.opens.coordinates i).left) (fun i => (D.opens.coordinates i).left_C)
      (fun i j ne => (on_both_charts D i j ne).1)
  · exact on_chart D i₀ neg tree simple (second_centers D) D.ambient.second
      (fun i => (D.opens.coordinates i).right) (fun i => (D.opens.coordinates i).right_C)
      (fun i j ne => (on_both_charts D i j ne).2)

end QHD.StacksBridge.OpenCech.Crossings

#print axioms QHD.StacksBridge.OpenCech.Crossings.on_chart
#print axioms QHD.StacksBridge.OpenCech.Crossings.transverse
