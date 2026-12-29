import QHD.StacksBridge.DegreeZeroLifting

/-! # Rational graphs and the geometric genus of the resolution

The components are embedded projective lines. Stabilization on their
thickenings proves finiteness of H¹ before we use its dimension. The
converse to the numerical criterion uses the zero twist of the structure
sheaf and needs no pluricanonical power or smoothing.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} [IsProper f] [IsIntegral X] [IsLocallyNoetherian X]
    [(structureModule X).IsCoherent] [IsLocalRing A] [IsNoetherianRing A]
    {D : TangentCharts Y E M V}

theorem finite_genus (snc : D.transverse) (r : ExceptionalFamily f E) :
    FiniteDimensional K (fieldH ρ f 1 (structureModule X)) := by
  let O := structureModule X
  have a := (twists snc (unit_inv X) (unit_degree Y)).restrictions
  have hf := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E a)
  letI : FiniteDimensional K (fieldH ρ f 1 (twisted E O 0)) :=
    twisted_finite ρ f E O r hf (B := 0) le_rfl
  exact Module.Finite.equiv (fieldEquiv ρ f 1 (origin E O))

/-- The arithmetic genus of every nonempty effective exceptional cycle
is bounded above by the geometric genus, including on nonrational graphs. -/
theorem cycle_genus_bound (snc : D.transverse) (r : ExceptionalFamily f E)
    {T : ICycle ι} (ht : 0 ≤ T) (hn : T ≠ 0) :
    2 + M.canonicalExpression T ≤ 2 * (hDim ρ f 1 (structureModule X) : ℤ) := by
  let O := structureModule X
  have a := (twists snc (unit_inv X) (unit_degree Y)).restrictions
  have hf := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E a)
  have v := dimensions_valid ρ f E O r hf
  have l := dimensions_line ρ f E r a
  letI := (block_finite ρ f E O hf (B := 0) le_rfl ht).1
  have hconst : 1 ≤ (dimensions ρ f E O).im 0 T :=
    image_pos (restriction ρ f E O 0 T)
      (restriction_witness ρ f E O (fun i => ⟨_,one_ne D i⟩) T ht hn)
  have h := (CycleDimensions.originData v l).euler_formula T ht
  change 2 * (((dimensions ρ f E O).q0 0 T : ℤ) - (dimensions ρ f E O).q1 0 T) =
    M.eulerTwice 0 T at h
  have hz : Intersection.degreeSum T (0 : ICycle ι) = 0 := by
    simp [Intersection.degreeSum]
  rw [Intersection.eulerTwice, hz] at h
  obtain ⟨_,h₀,h₁⟩ := v.bounds 0 T le_rfl ht
  rw [dimensions_origin] at h₁
  change 2 + M.canonicalExpression T ≤ 2 * (hDim ρ f 1 O : ℤ)
  omega

theorem vanishing_of_numerical (snc : D.transverse) (r : ExceptionalFamily f E)
    (hr : M.RationalNumerical) : Subsingleton (fieldH ρ f 1 (structureModule X)) := by
  let O := structureModule X
  have a := (twists snc (unit_inv X) (unit_degree Y)).restrictions
  have hf := layers_finite_of_components ρ f E O (components_finite_of_p1 ρ f E a)
  have h := CycleDimensions.vanishing_of_nef (dimensions_valid ρ f E O r hf)
    (dimensions_line ρ f E r a) hr (B := 0) le_rfl
    (fun i => le_of_eq (CycleDimensions.irow_origin M i))
  rw [dimensions_origin] at h
  have hz : hDim ρ f 1 O = 0 := by omega
  letI : FiniteDimensional K (fieldH ρ f 1 O) := finite_genus snc r
  unfold hDim at hz
  exact Module.finrank_zero_iff.mp hz

theorem numerical_iff_vanishing (snc : D.transverse) (r : ExceptionalFamily f E) :
    M.RationalNumerical ↔ Subsingleton (fieldH ρ f 1 (structureModule X)) :=
  ⟨vanishing_of_numerical snc r, numerical snc r⟩

end QHD.StacksBridge.OpenCech.Pluri

#print axioms QHD.StacksBridge.OpenCech.Pluri.finite_genus
#print axioms QHD.StacksBridge.OpenCech.Pluri.cycle_genus_bound
#print axioms QHD.StacksBridge.OpenCech.Pluri.numerical_iff_vanishing
