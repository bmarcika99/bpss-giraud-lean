import QHD.StacksBridge.NodeDivision
import QHD.Log.EquationJet
import QHD.StacksBridge.CrossingValues

/-! The scalar read by the two branches is constructed from one affine
field. First divide out the two twisting factors, then use membership
in the kernel of the normal map to divide each derivative by its equation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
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

namespace Forest

variable {T N : X.Modules}

def Coefficients (E : ι → X.IdealSheafData) (W : ICycle ι) (i j : ι) (U : X.affineOpens)
    [Algebra K Γ(X,U.val)] (inc : S ⟶ T)
    (d : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val))
    (z : Γ(twisted E S W,U.val)) (b : ι → Γ(X,U.val)) : Prop :=
  ∃ v : Γ(S,U.val), nodeFactor (U := U) W i j d.x • v =
    (cycleTwistι (integralCycleIdeal E W) S).app U.val z ∧
    ∀ k, d.fields (inc.app U.val v) (d.x k) = d.x k * b k

theorem coefficients_exist [S.IsCoherent]
    (E : ι → X.IdealSheafData) (W : ICycle ι) (i j : ι) (U : X.affineOpens)
    [Algebra K Γ(X,U.val)] (inc : S ⟶ T)
    (d : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val))
    (ex : Function.Exact (ExactSections.onRing inc U.val) d.normal)
    (hi : ∀ r ∈ (E i).ideal U, d.x i ∣ r) (hj : ∀ r ∈ (E j).ideal U, d.x j ∣ r)
    (z : Γ(twisted E S W,U.val)) :
    ∃ b, Coefficients (N := N) E W i j U inc d z b := by
  obtain ⟨v,hv⟩ := divide_node (S := S) E U W i j d.x hi hj z
  have he : d.normal (inc.app U.val v) = 0 := (ex (inc.app U.val v)).mpr ⟨v,rfl⟩
  choose b hb using (d.kernel _).mp he
  exact ⟨b,v,hv,hb⟩

/-- Check the two ordinary first jets in a fixed polynomial coordinate.
The restriction of the other equation is a simple parameter p. The
conormal class of this branch's own equation has unit coefficient u. -/
def BranchJets (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (S : X.Modules) (W : ICycle ι) (i j : ι)
    (a : K) (c : Kˣ) (P Q : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] Polynomial K)
    (U : X.affineOpens) (q : Γ(twisted E S W,U.val) → ι → K) : Prop :=
  ∃ p u : Polynomial K, p.eval a = 0 ∧ p.derivative.eval a ≠ 0 ∧ u.eval a ≠ 0 ∧
    ∀ x z, branch E S W U i z = atOpen ρ f _ U.val x →
      EquationJet a c (q z j) (P x) 0 p ∧ EquationJet a c (q z i) (P x) (Q x) u

variable {a₀ : K} {c : Kˣ} {D B : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] Polynomial K}
    {q : Γ(twisted E S W,U.val) → ι → K}

theorem BranchJets.values (h : BranchJets ρ f E S W i j a₀ c D B U q)
    (x : fieldH ρ f 0 (onComponent E S W i)) (z : Γ(twisted E S W,U.val))
    (hz : branch E S W U i z = atOpen ρ f _ U.val x) :
    (D x).eval a₀ = 0 ∧ (c : K) * (B x).eval a₀ = q z i ∧
      (c : K) * (D x).derivative.eval a₀ = q z j := by
  obtain ⟨p,u,hp,hd,hu,test⟩ := h
  obtain ⟨ht,hn⟩ := test x z hz
  obtain ⟨ha,he⟩ := ht.parameter c.ne_zero hp hd
  exact ⟨ha,hn.conormal hu ha,he⟩

theorem BranchJets.logarithmic [S.IsCoherent]
    (h : BranchJets ρ f E S W i j a₀ c D B U q)
    (x : fieldH ρ f 0 (onComponent E S W i)) : (D x).eval a₀ = 0 := by
  obtain ⟨z,hz⟩ := πD_onto E S W (basisCycle i) U (atOpen ρ f _ U.val x)
  exact (h.values x z hz).1

end Forest

namespace SNCFrames

attribute [local instance] normalSum_qc

variable [CharZero K] {T : X.Modules} {Y : ι → EmbeddedLine ρ f} {d : PowerData K H M}
    {B : ParameterAtlas d} {V : Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    {D : NormalEquations Y M T V} [T.IsQuasicoherent]
    (G : SNCFrames D E O L B)

/-- The selected point is on both equations. The test only concerns
their ordinary jets for lifts obtained from the given normal map. -/
def AtNode (W : ICycle ι) (i j : ι)
    (R : ∀ U : X.affineOpens, (Γ(twisted E D.presentation.logSheaf W,U.val) → ι → K) → Prop) :
    Prop :=
  (G.left.ringData.places.meets i ∧ G.left.ringData.places.meets j ∧
    ∃ pt : Γ(X,V.U) →+* K, pt (D.left.x i) = 0 ∧ pt (D.left.x j) = 0 ∧
      ∀ b : Γ(twisted E D.presentation.logSheaf W,V.U) → ι → Γ(X,V.U),
        (∀ z, Forest.Coefficients (N := normalSum Y M) E W i j ⟨V.U,V.affineU⟩
        (kernel.ι D.presentation.derivative) D.left z (b z)) →
        R ⟨V.U,V.affineU⟩ (fun z k => pt (b z k))) ∨
  (G.right.ringData.places.meets i ∧ G.right.ringData.places.meets j ∧
    ∃ pt : Γ(X,V.V) →+* K, pt (D.right.x i) = 0 ∧ pt (D.right.x j) = 0 ∧
      ∀ b : Γ(twisted E D.presentation.logSheaf W,V.V) → ι → Γ(X,V.V),
        (∀ z, Forest.Coefficients (N := normalSum Y M) E W i j ⟨V.V,V.affineV⟩
        (kernel.ι D.presentation.derivative) D.right z (b z)) →
        R ⟨V.V,V.affineV⟩ (fun z k => pt (b z k)))

variable {G}

theorem AtNode.read [D.presentation.logSheaf.IsCoherent]
    {R : ∀ U : X.affineOpens, (Γ(twisted E D.presentation.logSheaf W,U.val) → ι → K) → Prop}
    (h : G.AtNode W i j R) :
    (∃ q, R ⟨V.U,V.affineU⟩ q) ∨ (∃ q, R ⟨V.V,V.affineV⟩ q) := by
  rcases h with ⟨hi,hj,pt,_,_,test⟩ | ⟨hi,hj,pt,_,_,test⟩
  · choose b hb using Forest.coefficients_exist (N := normalSum Y M)
      E W i j ⟨V.U,V.affineU⟩ (kernel.ι D.presentation.derivative) D.left D.left_exact
      (fun r hr => (G.left_eq.equation i hi r).mp hr)
      (fun r hr => (G.left_eq.equation j hj r).mp hr)
    exact Or.inl ⟨_,test b hb⟩
  · choose b hb using Forest.coefficients_exist (N := normalSum Y M)
      E W i j ⟨V.V,V.affineV⟩ (kernel.ι D.presentation.derivative) D.right D.right_exact
      (fun r hr => (G.right_eq.equation i hi r).mp hr)
      (fun r hr => (G.right_eq.equation j hj r).mp hr)
    exact Or.inr ⟨_,test b hb⟩

end SNCFrames
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.coefficients_exist
#print axioms QHD.StacksBridge.OpenCech.Forest.BranchJets.values
#print axioms QHD.StacksBridge.OpenCech.Forest.BranchJets.logarithmic
#print axioms QHD.StacksBridge.OpenCech.SNCFrames.AtNode.read
