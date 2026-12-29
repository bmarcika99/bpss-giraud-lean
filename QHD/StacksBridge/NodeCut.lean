import QHD.StacksBridge.NonedgeSeparation
import QHD.StacksBridge.CrossingValues

/-! Forgetting one factor of the j-th ideal on the i-th component.
The two representatives have the same generic function. Their equality
tests agree because i and j are distinct. This gives the injection
and a simultaneous lift with zero on the j-th branch. -/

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

namespace FramedOpen

def Lowered (B : FramedOpen ρ f E O S L atlas U) (W : ICycle ι) (i j : ι)
    (x : fieldSections ρ f (onComponent E O (W + basisCycle j) i) U.val)
    (y : fieldSections ρ f (onComponent E O W i) U.val) : Prop :=
  ∃ s : H, B.functions.Represents (W + basisCycle j) i s x ∧ B.functions.Represents W i s y

variable {B : FramedOpen ρ f E O S L atlas U}
    {x x' : fieldSections ρ f (onComponent E O (W + basisCycle j) i) U.val}
    {y y' : fieldSections ρ f (onComponent E O W i) U.val}

theorem Lowered.add (h : B.Lowered W i j x y) (k : B.Lowered W i j x' y') :
    B.Lowered W i j (x+x') (y+y') := by
  obtain ⟨s,hx,hy⟩ := h
  obtain ⟨t,hx',hy'⟩ := k
  exact ⟨s+t,hx.add hx',hy.add hy'⟩

theorem Lowered.smul (h : B.Lowered W i j x y) (k : K) :
    B.Lowered W i j (k • x) (k • y) := by
  obtain ⟨s,hx,hy⟩ := h
  exact ⟨k • s,hx.coeff k,hy.coeff k⟩

theorem Lowered.restrictTo (h : B.Lowered W i j x y)
    {B' : FramedOpen ρ f E O S L atlas U'} {l : U'.val ≤ U.val}
    (c : CompatibleFrames l B B') :
    B'.Lowered W i j (restrict ρ f _ l x) (restrict ρ f _ l y) := by
  obtain ⟨s,hx,hy⟩ := h
  exact ⟨s,hx.restrict c.functions,hy.restrict c.functions⟩

variable [O.IsCoherent]

theorem Lowered.equal_iff (h : B.Lowered W i j x y) (k : B.Lowered W i j x' y')
    (hW : 0 ≤ W) (ne : i ≠ j) : x = x' ↔ y = y' := by
  obtain ⟨s,hx,hy⟩ := h
  obtain ⟨t,hx',hy'⟩ := k
  have hleft := hx.eq_iff hx' (add_nonneg hW (basis_nonneg j))
  have hright := hy.eq_iff hy' hW
  constructor
  · intro hxx
    apply hright.mpr
    simpa only [Pi.add_apply,basisCycle_other ne,add_zero] using hleft.mp hxx
  · intro hyy
    apply hleft.mpr
    simpa only [Pi.add_apply,basisCycle_other ne,add_zero] using hright.mp hyy

theorem lower_exists (B : FramedOpen ρ f E O S L atlas U) (hW : 0 ≤ W)
    (i j : ι) (x : fieldSections ρ f (onComponent E O (W + basisCycle j) i) U.val) :
    ∃ y, B.Lowered W i j x y := by
  letI : O.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent O
  obtain ⟨s,t,ht,hx⟩ := B.functions.representative (W + basisCycle j) i x
  let g := sheafFlag ρ f E O U.val
  let z := sectionMap ρ f U.val (cycleTwistι (integralCycleIdeal E (W + basisCycle j)) O) t
  have h : z ∈ g.cut (W + basisCycle j) := ⟨t,rfl⟩
  rw [← bump_eq_add_basis] at h
  obtain ⟨q,hq⟩ := (show ∃ q, sectionMap ρ f U.val (cycleTwistι (integralCycleIdeal E W) O) q = z
    from g.nested W j hW h)
  exact ⟨(branchπ E O W i).app U.val q,s,⟨t,ht,hx⟩,q,
    (congrArg B.functions.generic hq).trans ht,rfl⟩

theorem Lowered.pair (h : B.Lowered W i j x y) (hW : 0 ≤ W) :
    Forest.PairLift E O W U i j y 0 := by
  obtain ⟨s,hs,q,hq,ey⟩ := h
  have hz : projectBranch ρ f E O W j U.val q = 0 := by
    apply (branch_kernel j (ρ := ρ) (f := f) (E := E) (F := O) (W := W) (U := U.val) q).mpr
    apply (B.functions.cut_iff hW (basis_nonneg j) q).mpr
    rw [hq]
    exact hs.fits (add_nonneg hW (basis_nonneg j))
  exact ⟨q,ey,hz⟩

end FramedOpen

namespace RationalPair

def Lowered (C : RationalPair ρ f E O S L atlas) (W : ICycle ι) (i j : ι)
    (x : fieldH ρ f 0 (onComponent E O (W + basisCycle j) i))
    (y : fieldH ρ f 0 (onComponent E O W i)) : Prop :=
  C.left.Lowered W i j (atOpen ρ f _ C.opens.U x) (atOpen ρ f _ C.opens.U y) ∧
  C.right.Lowered W i j (atOpen ρ f _ C.opens.V x) (atOpen ρ f _ C.opens.V y)

variable [O.IsCoherent] {C : RationalPair ρ f E O S L atlas}
    {x x' : fieldH ρ f 0 (onComponent E O (W + basisCycle j) i)}
    {y y' : fieldH ρ f 0 (onComponent E O W i)}

theorem Lowered.equal_iff (h : C.Lowered W i j x y) (k : C.Lowered W i j x' y')
    (hW : 0 ≤ W) (ne : i ≠ j) : x = x' ↔ y = y' := by
  have a := h.1.equal_iff k.1 hW ne
  have b := h.2.equal_iff k.2 hW ne
  constructor
  · intro e
    apply C.opens.joint
    · exact a.mp (congrArg (atOpen ρ f _ C.opens.U) e)
    · exact b.mp (congrArg (atOpen ρ f _ C.opens.V) e)
  · intro e
    apply C.opens.joint
    · exact a.mpr (congrArg (atOpen ρ f _ C.opens.U) e)
    · exact b.mpr (congrArg (atOpen ρ f _ C.opens.V) e)

theorem lower_exists (C : RationalPair ρ f E O S L atlas) (hW : 0 ≤ W) (ne : i ≠ j)
    (x : fieldH ρ f 0 (onComponent E O (W + basisCycle j) i)) :
    ∃ y, C.Lowered W i j x y := by
  obtain ⟨u,hu⟩ := C.left.lower_exists hW i j (atOpen ρ f _ C.opens.U x)
  obtain ⟨v,hv⟩ := C.right.lower_exists hW i j (atOpen ρ f _ C.opens.V x)
  have hc := ((hu.restrictTo C.left_res).equal_iff (hv.restrictTo C.right_res) hW ne).mp
    ((atOpen_res ρ f _ C.opens.l x).trans (atOpen_res ρ f _ C.opens.r x).symm)
  obtain ⟨y,ey,fy⟩ := C.opens.descend (ρ := ρ) (f := f) (F := onComponent E O W i) u v hc
  refine ⟨y,?_,?_⟩
  · rw [ey]; exact hu
  · rw [fy]; exact hv

/-- The subspace obtained by adding Eⱼ embeds into the old restriction
and every vector in its image can be paired with the zero section on Eⱼ. -/
theorem node_inclusion (C : RationalPair ρ f E O S L atlas) (hW : 0 ≤ W) (ne : i ≠ j) :
    ∃ m : fieldH ρ f 0 (onComponent E O (W + basisCycle j) i) →ₗ[K]
        fieldH ρ f 0 (onComponent E O W i),
      Function.Injective m ∧ ∀ x, Forest.Match C.opens ρ f E O W i j (m x) 0 := by
  choose m hm using C.lower_exists hW ne
  let g : fieldH ρ f 0 (onComponent E O (W + basisCycle j) i) →ₗ[K]
      fieldH ρ f 0 (onComponent E O W i) :=
    { toFun := m
      map_add' := by
        intro x y
        have h : C.Lowered W i j (x+y) (m x + m y) := by
          unfold Lowered
          simp only [map_add]
          exact ⟨(hm x).1.add (hm y).1,(hm x).2.add (hm y).2⟩
        exact ((hm (x+y)).equal_iff h hW ne).mp rfl
      map_smul' := by
        intro k x
        have h : C.Lowered W i j (k • x) (k • m x) := by
          unfold Lowered
          simp only [map_smul]
          exact ⟨(hm x).1.smul k,(hm x).2.smul k⟩
        exact ((hm (k • x)).equal_iff h hW ne).mp rfl }
  refine ⟨g,fun x y h => ((hm x).equal_iff (hm y) hW ne).mpr h,?_⟩
  intro x
  unfold Forest.Match
  simp only [map_zero]
  exact ⟨(hm x).1.pair hW,(hm x).2.pair hW⟩

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.node_inclusion
