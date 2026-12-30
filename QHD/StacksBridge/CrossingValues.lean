import QHD.StacksBridge.ForestSections
import QHD.StacksBridge.ChainSections

/-! # Evaluating a field at a crossing

For the two scalar readings use a single functional on the affine lift.
Only one affine containing the node is needed. Vanishing of a line value
is checked by membership in the sum of the two ideal multiples. -/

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

namespace Forest

variable {C : Cover X} {M : Intersection ι} {j : ι}

def SharedOn (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i j : ι)
    (u : fieldH ρ f 0 (onComponent E F W i) → K)
    (v : fieldH ρ f 0 (onComponent E F W j) → K) (U : X.affineOpens) : Prop :=
  ∃ q : Γ(twisted E F W,U.val) → K,
    (∀ x z, branch E F W U i z = atOpen ρ f _ U.val x → u x = q z) ∧
    (∀ y z, branch E F W U j z = atOpen ρ f _ U.val y → v y = q z)

def Shared (C : Cover X) (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i j : ι)
    (u : fieldH ρ f 0 (onComponent E F W i) → K)
    (v : fieldH ρ f 0 (onComponent E F W j) → K) : Prop :=
  SharedOn ρ f E F W i j u v ⟨C.U,C.affineU⟩ ∨
  SharedOn ρ f E F W i j u v ⟨C.V,C.affineV⟩

theorem Shared.equal {u : fieldH ρ f 0 (onComponent E F W i) → K}
    {v : fieldH ρ f 0 (onComponent E F W j) → K}
    {x : fieldH ρ f 0 (onComponent E F W i)} {y : fieldH ρ f 0 (onComponent E F W j)}
    (a : Shared C ρ f E F W i j u v) (e : Match C ρ f E F W i j x y) : u x = v y := by
  rcases a with ⟨q,h,k⟩|⟨q,h,k⟩
  · obtain ⟨z,l,r⟩ := e.1
    exact (h x z l).trans (k y z r).symm
  · obtain ⟨z,l,r⟩ := e.2
    exact (h x z l).trans (k y z r).symm

def InNode (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι)
    (i j : ι) (U : X.affineOpens) (z : Γ(twisted E F W,U.val)) : Prop :=
  z ∈ (E i).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val)) ⊔
    (E j).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val))

def ZeroAt (C : Cover X) (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i j : ι)
    (u : fieldH ρ f 0 (onComponent E F W i) → K) : Prop :=
  ∀ x, u x = 0 → ∀ U : X.affineOpens, (U.val = C.U ∨ U.val = C.V) →
    ∀ z, branch E F W U i z = atOpen ρ f _ U.val x → InNode E F W i j U z

theorem match_of_zero [F.IsCoherent]
    {u : fieldH ρ f 0 (onComponent E F W i) → K}
    {v : fieldH ρ f 0 (onComponent E F W j) → K}
    (a : ZeroAt C ρ f E F W i j u) (b : ZeroAt C ρ f E F W j i v)
    {x : fieldH ρ f 0 (onComponent E F W i)} {y : fieldH ρ f 0 (onComponent E F W j)}
    (hx : u x = 0) (hy : v y = 0) : Match C ρ f E F W i j x y := by
  have pair (U : X.affineOpens) (h : U.val = C.U ∨ U.val = C.V) :
      PairLift E F W U i j (atOpen ρ f _ U.val x) (atOpen ρ f _ U.val y) := by
    obtain ⟨s,hs⟩ := πD_onto E F W (basisCycle i) U (atOpen ρ f _ U.val x)
    obtain ⟨t,ht⟩ := πD_onto E F W (basisCycle j) U (atOpen ρ f _ U.val y)
    change branch E F W U i s = atOpen ρ f _ U.val x at hs
    change branch E F W U j t = atOpen ρ f _ U.val y at ht
    have hu := a x hx U h s hs
    have hv := b y hy U h t ht
    unfold InNode at hu hv
    rw [sup_comm] at hv
    rw [← hs,← ht,crossing_iff]
    exact Submodule.sub_mem _ hu hv
  exact ⟨pair ⟨C.U,C.affineU⟩ (.inl rfl),pair ⟨C.V,C.affineV⟩ (.inr rfl)⟩

end Forest

/-- Only per-component data and an affine reading at each internal
edge. Joint detection and the crossing rule are consequences. -/
structure CoreCharts (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (t : ComponentSequences E O S L) (C : Cover X) where
  ev : ∀ i : ι, ι → CoreSpace ρ f E S i →ₗ[K] K × K
  unitNormal : ∀ i, 3 ≤ M.valency i → ∃ y : CoreSpace ρ f E O i, ∀ j,
    M.Adjacent i j → ev i j (fieldMap ρ f 0 (t 0 i le_rfl).normal y) = (1,0)
  reading : ∀ i j k, M.valency i = 2 → M.Adjacent i j → M.Adjacent i k → j ≠ k →
    QHD.Log.ChainReading (-M.entry i i).toNat (ev i j) (ev i k)
  endpoints : ∀ i j k, M.valency i = 2 → M.Adjacent i j → M.Adjacent i k → j ≠ k →
    Function.Injective (ev i j) ∧ ∀ x,
      ev i k x = ((ev i j x).1 + ((-M.entry i i).toNat : K) * (ev i j x).2,
        -(ev i j x).2)
  edge : ∀ i j, CoreEdge M i j →
    Forest.Shared C ρ f E S 0 i j (fun x => (ev i j x).2) (fun y => (ev j i y).1)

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

def RationalPair.coreEndpointEvaluation [S.IsCoherent] (C : RationalPair ρ f E O S L atlas)
    (a : CoreCharts ρ f M t C.opens)
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M)) :
    CoreEndpointEvaluation ρ f M t where
  ev := a.ev
  unitNormal := a.unitNormal
  endpoints := a.endpoints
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
