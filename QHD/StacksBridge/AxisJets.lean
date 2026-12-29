import QHD.StacksBridge.AxisReading
import QHD.StacksBridge.CrossingJets

/-! # The node operator from the full product lift

A lift divided by the two node equations differs from the full
division by precisely the product of the remaining factors. Compare
the actions before evaluating, so that a single affine lift works
for the two branches with their respective coordinates.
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

variable [Algebra K Γ(X,U.val)] {B : FramedOpen ρ f E O S L atlas U}

namespace AxisPatch

variable (D : AxisPatch B)

def Coefficients (W : ICycle ι) (i j : ι)
    (b : Γ(twisted E S W,U.val) → ι → Γ(X,U.val)) : Prop :=
  ∀ z, ∃ v : Γ(S,U.val), Forest.nodeFactor (U := U) W i j D.x • v =
    (cycleTwistι (integralCycleIdeal E W) S).app U.val z ∧
    ∀ k, D.δ v (D.x k) = D.x k * b z k

variable {D} {b : Γ(twisted E S W,U.val) → ι → Γ(X,U.val)}

theorem Coefficients.swap (h : D.Coefficients W i j b) : D.Coefficients W j i b := by
  intro z
  obtain ⟨v,hv,he⟩ := h z
  refine ⟨v,?_,he⟩
  simpa only [Forest.nodeFactor,or_comm] using hv

theorem ne (D : AxisPatch B) (k : ι) : D.x k ≠ 0 := by
  intro e
  exact D.equation_ne k (by rw [e,map_zero])

private theorem Coefficients.cancel (h : D.Coefficients W i j b)
    (z : Γ(twisted E S W,U.val)) (v : Γ(S,U.val))
    (hv : equationProduct D.x W • v =
      (cycleTwistι (integralCycleIdeal E W) S).app U.val z)
    (k : ι) {r : Γ(X,U.val)} (hr : D.δ v (D.x k) = D.x k * r) :
    b z k = outsideProduct D.x W i j * r := by
  letI : IsDomain Γ(X,U.val) := B.ringData.normal.domain
  let n := Forest.nodeFactor (U := U) W i j D.x
  have hn : n ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun t _ => pow_ne_zero _ ?_
    split
    · exact D.ne _
    · exact one_ne_zero
  obtain ⟨w,hw,he⟩ := h z
  have hdiv : n • w = (n * outsideProduct D.x W i j) • v := by
    rw [show n * outsideProduct D.x W i j = equationProduct D.x W from
      (equationProduct_split D.x W i j).symm,hv]
    exact hw
  have hd := congrArg (fun t => D.δ t (D.x k)) hdiv
  change D.δ (n • w) (D.x k) =
    D.δ ((n * outsideProduct D.x W i j) • v) (D.x k) at hd
  rw [map_smul,map_smul] at hd
  change n * D.δ w (D.x k) = n * outsideProduct D.x W i j * D.δ v (D.x k) at hd
  rw [he,hr] at hd
  apply mul_left_cancel₀ (mul_ne_zero hn (D.ne k))
  linear_combination hd

theorem jets [S.IsCoherent] (hW : 0 ≤ W) (h : D.Coefficients W i j b)
    (a : K) (c : Kˣ) (hz : (D.axis i).point a (D.x j) = 0)
    (hs : ((D.axis i).proj (D.x j)).derivative.eval a ≠ 0)
    (hc : (c : K) = (D.axis i).point a (outsideProduct D.x W i j))
    {p q : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] Polynomial K}
    (read : ∀ y, D.Reads W i y (p y) (q y)) :
    Forest.BranchJets ρ f E S W i j a c p q U
      (fun z k => (D.axis i).point a (b z k)) := by
  refine ⟨(D.axis i).proj (D.x j),1,hz,hs,by simp,?_⟩
  intro y z hy
  obtain ⟨v,hv⟩ := divide_product (S := S) E U D.x D.equation W z
  obtain ⟨r,hr⟩ := D.log v i
  obtain ⟨s,hs'⟩ := D.log v j
  have hr' : D.Reads W i y ((D.axis i).proj (D.δ v (D.axis i).z)) ((D.axis i).proj r) :=
    ⟨v,r,D.lift_of_branch z hy hv,hr,rfl,rfl⟩
  obtain ⟨hp,hq⟩ := (read y).unique hr' hW
  change EquationJet a (c : K) ((D.axis i).point a (b z j)) (p y) 0
      ((D.axis i).proj (D.x j)) ∧
    EquationJet a (c : K) ((D.axis i).point a (b z i)) (p y) (q y) 1
  rw [hp,hq,h.cancel z v hv i hr,h.cancel z v hv j hs',map_mul,map_mul,← hc]
  exact (D.axis i).jets (D.δ v) hr hs' a c

end AxisPatch

/-- Only line coordinates and the scalar embedding must be chosen.
The derivation on a patch comes from the kernel presentation. -/
structure AxisFunctions (B : FramedOpen ρ f E O S L atlas U)
    (x : ι → Γ(X,U.val)) [Algebra K Γ(X,U.val)] where
  axis : ∀ i, AffineAxis K (x i)
  meets : ∀ i, B.ringData.places.meets i
  base : ∀ k, B.ringData.j (algebraMap K Γ(X,U.val) k) = algebraMap K H k

variable [CharZero K] {T N : X.Modules} {Y : ι → EmbeddedLine ρ f}
    {d : PowerData K H M} {Z : ParameterAtlas d}

def FramedOpen.EquationChart.patch
    {F : FramedOpen ρ f E O S L Z.atlas U} {inc : S ⟶ T}
    {D : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val)}
    (h : F.EquationChart (N := N) (B := Z) Y inc D)
    (ex : Function.Exact (ExactSections.onRing inc U.val) D.normal)
    (c : AxisFunctions F D.x) : AxisPatch F where
  x := D.x
  axis := c.axis
  δ := D.fields.comp (ExactSections.onRing inc U.val)
  base := c.base
  meets := c.meets
  equation i := h.equation i (c.meets i)
  loc i := h.localValues i (c.meets i)
  second := Z.second_parameter
  log v i := (D.kernel _).mp ((ex _).mpr ⟨v,rfl⟩) i
  action := D.matches_all (ExactSections.onRing inc U.val) F.fields.matrix h.columns

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AxisPatch.Coefficients.swap
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.jets
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.EquationChart.patch
