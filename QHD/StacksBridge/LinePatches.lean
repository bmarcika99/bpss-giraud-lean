import QHD.StacksBridge.LineRestriction
import QHD.StacksBridge.LineIncidence
import QHD.StacksBridge.AxisJets

/-! # Constructing the affine axes from closed immersions

The kernel is computed on the given affine. In particular the
nontriviality of the polynomial quotient forces visibility, so the
equation can be used without assuming that this component is met.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

variable {Y : ι → EmbeddedLine ρ f} {V : Cover X}

/-- A condition only on the two opens and the embedded curves. -/
structure LineOpens (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (V : Cover X) : Prop where
  left : ∀ i, (Y i).j ⁻¹ᵁ V.U = LineCoordinates.chart K 0
  right : ∀ i, (Y i).j ⁻¹ᵁ V.V = LineCoordinates.chart K 1
  finite : ContainsCrossings E V.U

/-- The two algebras used by the normal operators are over the given base. -/
structure LineCover (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData) (V : Cover X)
    [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)] : Prop extends LineOpens Y E V where
  baseU : OverBase ρ f V.U
  baseV : OverBase ρ f V.V

theorem LineOpens.canonical (h : LineOpens Y E V) :
    letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
    letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
    LineCover Y E V := by
  letI : Algebra K Γ(X,V.U) := sectionAlgebra ρ f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra ρ f V.V
  exact ⟨h,sectionAlgebra_overBase ρ f V.U,sectionAlgebra_overBase ρ f V.V⟩

def LineOpens.coordinates (h : LineOpens Y E V) (i : ι) :
    LineCoordinates.Pair K ((Y i).j ⁻¹ᵁ V.U) ((Y i).j ⁻¹ᵁ V.V) :=
  LineCoordinates.of_opens (h.left i) (h.right i)

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

/-- A polynomial quotient cannot be the zero ring. -/
theorem meets_of_reading (Y : EmbeddedLine ρ f) (h : Y.j.ker = E i)
    (e : Γ(pLine K,Y.j ⁻¹ᵁ U.val) ≃+* Polynomial K) : B.ringData.places.meets i := by
  by_contra hn
  have h1 := (B.ringData.mem_of_order (i := i) 1).mpr (Or.inr hn)
  have he := (Y.readOn_kernel h U e 1).mpr h1
  rw [map_one] at he
  exact one_ne_zero he

variable [Algebra K Γ(X,U.val)]

theorem scalar_embedding (h : OverBase ρ f U.val) (c : K) :
    B.ringData.j (algebraMap K Γ(X,U.val) c) = algebraMap K H c := by
  have he := B.functions.constants c (1 : H)
  rw [smul_eq_mul,mul_one,Algebra.smul_def,mul_one] at he
  exact (congrArg (fun r : Γ(X,U.val) => B.ringData.j r) (h c).symm).trans he

def readAxes (Y : ι → EmbeddedLine ρ f) (ker : ∀ i, (Y i).j.ker = E i)
    (x : ι → Γ(X,U.val))
    (eq : ∀ i, B.ringData.places.meets i → ∀ t, t ∈ (E i).ideal U ↔ x i ∣ t)
    (base : OverBase ρ f U.val)
    (e : ∀ i, Γ(pLine K,(Y i).j ⁻¹ᵁ U.val) ≃+* Polynomial K)
    (hc : ∀ i c, e i (LineCoordinates.scalar K ((Y i).j ⁻¹ᵁ U.val) c) = Polynomial.C c) :
    AxisFunctions B x where
  axis i :=
    { proj := (Y i).polynomialMap U.val base (e i) (hc i)
      kernel t := ((Y i).readOn_kernel (ker i) U (e i) t).trans
        (eq i (B.meets_of_reading (Y i) (ker i) (e i)) t)
      z := Classical.choose ((Y i).readOn_onto U (e i) Polynomial.X)
      coord := Classical.choose_spec ((Y i).readOn_onto U (e i) Polynomial.X) }
  meets i := B.meets_of_reading (Y i) (ker i) (e i)
  base := B.scalar_embedding base

end FramedOpen
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.LineOpens.canonical
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.readAxes
