import QHD.Log.PrimitiveFromSNC
import QHD.StacksBridge.NormalEquations
import QHD.StacksBridge.NormalCriterion
import QHD.StacksBridge.NormalQuasicoherence

/-! # The affine SNC equations give the normal tests

The chart data refer to the sections of the kernel of the very same
normal derivative used in the tangent Euler calculation. Exactness at
the middle term holds on sections of any open.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {Y : ι → EmbeddedLine ρ f} {d : PowerData K H M} {B : ParameterAtlas d}
    {U : X.affineOpens} {V : Cover X}

namespace FramedOpen

variable [Algebra K Γ(X,U.val)]

structure EquationChart (F : FramedOpen ρ f E O S L B.atlas U)
    (Y : ι → EmbeddedLine ρ f) (inc : S ⟶ T)
    (a : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val)) : Prop where
  columns : a.MatchesColumns (ExactSections.onRing inc U.val) F.fields.matrix
  equation : ∀ i, F.ringData.places.meets i → ∀ t, t ∈ (E i).ideal U ↔ a.x i ∣ t
  localValues : ∀ i, F.ringData.places.meets i → (B.atlas.branch i).chart.LocalValues F.ringData.j
  chart : ∀ i, F.ringData.places.meets i → (Y i).InChart U.val

theorem EquationChart.test {F : FramedOpen ρ f E O S L B.atlas U}
    {a : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val)}
    {inc : S ⟶ T} (h : F.EquationChart (N := N) (B := B) Y inc a) (snc : a.Transverse)
    (ex : Function.Exact (ExactSections.onRing inc U.val) a.normal) (i : ι)
    (hi : F.ringData.places.meets i) :
    (Y i).InChart U.val ∧ F.PrimitiveNormal i :=
  ⟨h.chart i hi, a.primitive (ExactSections.onRing inc U.val) F.fields.matrix
    snc ex h.columns F.ringData.normal.scalar hi (F.ringData.cartier i)
    (h.equation i hi) (h.localValues i hi) (B.second_parameter i)⟩

end FramedOpen

attribute [local instance] normalSum_qc

variable [T.IsQuasicoherent] [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    {D : NormalEquations Y M T V}

namespace NormalEquations

theorem left_exact (D : NormalEquations Y M T V) :
    Function.Exact (ExactSections.onRing (kernel.ι D.presentation.derivative) V.U)
      D.left.normal := by
  intro v
  have e : D.presentation.derivative.app V.U v = D.left.normal v :=
    D.presentation.on_left v
  rw [← e]
  exact exact_app D.presentation.restriction.seq.exactness V.U v

theorem right_exact (D : NormalEquations Y M T V) :
    Function.Exact (ExactSections.onRing (kernel.ι D.presentation.derivative) V.V)
      D.right.normal := by
  intro v
  have e : D.presentation.derivative.app V.V v = D.right.normal v :=
    D.presentation.on_right v
  rw [← e]
  exact exact_app D.presentation.restriction.seq.exactness V.V v

end NormalEquations

/-- Fixing the cover at the outset prevents a mismatch between the
affine opens of the rational frames and the SNC presentation. -/
structure SNCFrames (D : NormalEquations Y M T V) (E : ι → X.IdealSheafData)
    (O L : X.Modules) (B : ParameterAtlas d) where
  left : FramedOpen ρ f E O D.presentation.logSheaf L B.atlas ⟨V.U,V.affineU⟩
  right : FramedOpen ρ f E O D.presentation.logSheaf L B.atlas ⟨V.V,V.affineV⟩
  overlap : FramedOpen ρ f E O D.presentation.logSheaf L B.atlas ⟨V.over,D.affineOver⟩
  left_res : CompatibleFrames V.l left overlap
  right_res : CompatibleFrames V.r right overlap
  left_eq : left.EquationChart (N := normalSum Y M) (B := B) Y (kernel.ι D.presentation.derivative) D.left
  right_eq : right.EquationChart (N := normalSum Y M) (B := B) Y (kernel.ι D.presentation.derivative) D.right
  other : overlap.ringData.places.other ⊆ left.ringData.places.other ∨
    overlap.ringData.places.other ⊆ right.ringData.places.other

namespace SNCFrames

variable (G : SNCFrames D E O L B)

def cover : RationalPair ρ f E O D.presentation.logSheaf L B.atlas where
  opens := V
  affineOver := D.affineOver
  left := G.left
  right := G.right
  overlap := G.overlap
  left_res := G.left_res
  right_res := G.right_res

theorem tests : G.cover.NormalTests Y where
  left := G.left_eq.test D.left_snc D.left_exact
  right := G.right_eq.test D.right_snc D.right_exact
  ordinary := G.other

end SNCFrames
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.NormalEquations.left_exact
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.tests
