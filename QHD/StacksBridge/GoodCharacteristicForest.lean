import QHD.StacksBridge.ForestComparison
import QHD.GoodCharacteristic.ZeroCoordinates

/-! # Glue normal coefficients in good characteristic

The marked coordinates and forest normalization are constructed by the
existing geometric argument. The principal determinant is the only
additional field hypothesis in this comparison. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {t : ComponentSequences E O S L}
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a}
    (C : RationalPair ρ f E O S L atlas)
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

/-- The geometric zero-block comparison using the determinant certificate. -/
theorem RationalPair.forest_bound_over {z : RCycle ι}
    (D : ForestMarks ρ f M z t C.opens) (hz : M.IsAnticanonical z)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (hc : M.CutConnected) (nodes : TwoNodes M)
    (forest : LeafPeelable M.Adjacent) (disj : Forest.DisjointOffEdges E M)
    (hbad : (M.principalBadInteger : K) ≠ 0)
    [FiniteDimensional K (zeroSections ρ f E M z S)]
    [FiniteDimensional K (zeroSections ρ f E M z O)] :
    Module.finrank K (zeroSections ρ f E M z S) ≤ Module.finrank K (zeroSections ρ f E M z O) := by
  let Z := D.coordinates hz simple hc nodes
  let N := C.forestNormalization D hz simple hc nodes forest disj
  have hs : ∀ i j, M.Adjacent i j → M.entry i j = 1 := by
    intro i j h
    simpa only [offWeight,if_neg h.1] using simple i j h
  exact N.bound_of_vanish (Z.vanish_of_principalBadInteger hs forest hbad)

end QHD.StacksBridge.OpenCech
