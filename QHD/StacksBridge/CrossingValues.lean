import QHD.StacksBridge.CoreCrossingValues
import QHD.StacksBridge.ChainSections

/-! # Compatibility construction of the older two-ended core evaluation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {i : ι} {t : ComponentSequences E O S L}

variable {M : Intersection ι}

def RationalPair.coreEvaluation [Infinite K] [S.IsCoherent] (C : RationalPair ρ f E O S L atlas)
    (a : CoreCharts ρ f M t C.opens)
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M)) :
    CoreEvaluation ρ f M t where
  ev := a.ev
  unitNormal := a.unitNormal
  glue i j k hi hj hk hne := chain_glue_of_reading o l t i hi
    (a.reading i j k hi hj hk hne)
  crossing x i j e := by
    let d := Forest.core_reduced M
    let u : Forest.Piece M.innerCycle := ⟨i,e.1⟩
    let v : Forest.Piece M.innerCycle := ⟨j,e.2.1⟩
    have h := Forest.match_read C.opens d (restriction ρ f E S 0 M.innerCycle x) u v
    rw [Forest.read_restriction,Forest.read_restriction] at h
    exact (a.edge i j e).equal h
  detect x h := by
    apply Forest.detect C.opens C.left.fields C.right.fields (W := 0) le_rfl (Forest.core_reduced M)
    intro i
    rw [map_zero,Forest.read_restriction]
    exact h i.val i.property

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.Shared.equal
#print axioms QHD.StacksBridge.OpenCech.Forest.match_of_zero
#print axioms QHD.StacksBridge.OpenCech.RationalPair.coreEvaluation
