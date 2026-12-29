import QHD.StacksBridge.NodeOperator
import QHD.StacksBridge.MarkedFields

/-! Pass from the ordinary first jets for the two local equations to
the core and zero-block comparison. For an edge leaving the zero block
we only use the coordinate on its endpoint in the block. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry QHD.Algebra QHD.Log
open OpenCech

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

attribute [local instance] normalSum_qc

namespace FieldCharts

variable [CharZero K] {T : X.Modules} {Y : ι → EmbeddedLine ρ f} {d : PowerData K H M}
    {B : ParameterAtlas d} {V : Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    {D : NormalEquations Y M T V} [T.IsQuasicoherent] {z : RCycle ι}
    {t : ComponentSequences E O D.presentation.logSheaf L}

structure JetChecks (F : FieldCharts ρ f M z t) (G : SNCFrames D E O L B) : Prop where
  core : ∀ i j, M.Adjacent i j → G.AtNode 0 i j (fun U q =>
    Forest.BranchJets ρ f E D.presentation.logSheaf 0 i j (F.mark i j) 1
      (F.core i).A (F.core i).B U q ∧
    Forest.BranchJets ρ f E D.presentation.logSheaf 0 j i (F.mark j i) 1
      (F.core j).A (F.core j).B U q)
  twist : ∀ (i : ZeroVertex M z) j, M.Adjacent i.val j →
    G.AtNode (beforeZeros M z) i.val j (fun U q =>
      Forest.BranchJets ρ f E D.presentation.logSheaf (beforeZeros M z) i.val j
        (F.mark i.val j) (F.scale i.val j) (F.twist i).A (F.twist i).B U q ∧
      ∀ hj : 0 < zeroBlock M z j,
        Forest.BranchJets ρ f E D.presentation.logSheaf (beforeZeros M z) j i.val
          (F.mark j i.val) (F.scale j i.val) (F.twist ⟨j,hj⟩).A (F.twist ⟨j,hj⟩).B U q)

variable {F : FieldCharts ρ f M z t} {G : SNCFrames D E O L B}

private theorem core_pair (U : X.affineOpens)
    (q : Γ(twisted E D.presentation.logSheaf 0,U.val) → ι → K)
    (l : Forest.BranchJets ρ f E D.presentation.logSheaf 0 i j (F.mark i j) 1
      (F.core i).A (F.core i).B U q)
    (r : Forest.BranchJets ρ f E D.presentation.logSheaf 0 j i (F.mark j i) 1
      (F.core j).A (F.core j).B U q) :
    Forest.SharedOn ρ f E D.presentation.logSheaf 0 i j
      (fun x => ((F.core i).fibre (F.mark i j) x).2)
      (fun y => ((F.core j).fibre (F.mark j i) y).1) U := by
  refine ⟨fun w => q w j,?_,?_⟩
  · intro x w hw
    simpa only [PolynomialField.fibre_apply,Units.val_one,one_mul] using (l.values x w hw).2.2
  · intro x w hw
    simpa only [PolynomialField.fibre_apply,Units.val_one,one_mul] using (r.values x w hw).2.1

private theorem twist_pair (i j : ZeroVertex M z) (U : X.affineOpens)
    (q : Γ(twisted E D.presentation.logSheaf (beforeZeros M z),U.val) → ι → K)
    (l : Forest.BranchJets ρ f E D.presentation.logSheaf (beforeZeros M z) i.val j.val
      (F.mark i.val j.val) (F.scale i.val j.val) (F.twist i).A (F.twist i).B U q)
    (r : Forest.BranchJets ρ f E D.presentation.logSheaf (beforeZeros M z) j.val i.val
      (F.mark j.val i.val) (F.scale j.val i.val) (F.twist j).A (F.twist j).B U q) :
    Forest.SharedOn ρ f E D.presentation.logSheaf (beforeZeros M z) i.val j.val
      (fun x => (F.value i j x).1) (fun y => (F.value j i y).2) U :=
  ⟨fun w => q w i.val,fun x w hw => (l.values x w hw).2.1,fun x w hw => (r.values x w hw).2.2⟩

theorem JetChecks.compatible [D.presentation.logSheaf.IsCoherent]
    (h : F.JetChecks G) : F.CompatibleAt V := by
  constructor
  · intro i j e x
    rcases (h.core i j e).read with ⟨q,l,_⟩ | ⟨q,l,_⟩
    · exact l.logarithmic x
    · exact l.logarithmic x
  · intro i j e x
    rcases (h.twist i j e).read with ⟨q,l,_⟩ | ⟨q,l,_⟩
    · exact l.logarithmic x
    · exact l.logarithmic x
  · intro i j e
    rcases (h.core i j e.2.2).read with ⟨q,l,r⟩ | ⟨q,l,r⟩
    · exact Or.inl (core_pair (F := F) ⟨V.U,V.affineU⟩ q l r)
    · exact Or.inr (core_pair (F := F) ⟨V.V,V.affineV⟩ q l r)
  · intro i j e
    rcases (h.twist i j.val e).read with ⟨q,l,r⟩ | ⟨q,l,r⟩
    · exact Or.inl (twist_pair (F := F) i j ⟨V.U,V.affineU⟩ q l (r j.property))
    · exact Or.inr (twist_pair (F := F) i j ⟨V.V,V.affineV⟩ q l (r j.property))

end FieldCharts
end QHD.StacksBridge

#print axioms QHD.StacksBridge.FieldCharts.JetChecks.compatible
