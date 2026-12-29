import QHD.StacksBridge.NonedgeSeparation
import QHD.StacksBridge.EquationProduct

/-! # The intersection graph of the actual supports

If two ideal sheaves are comaximal, multiply a local representative
on the first component by an element of the second ideal congruent
to 1 on the first. The resulting sections of the negative twist glue
because the order at the first component has not changed. This proves
the converse of disjoint_of_restrictions before choosing coordinates.
-/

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

variable [O.IsCoherent]

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

/-- A local lift of an arbitrary section with identical rational
representatives for the two component quotients. -/
theorem lift_comaximal (h : (E i).ideal U ⊔ (E j).ideal U = ⊤)
    (y : Γ(onComponent E O 0 i,U.val)) :
    ∃ (s : H) (x : Γ(onComponent E O (basisCycle j) i,U.val)),
      B.functions.Represents (basisCycle j) i s x ∧ B.functions.Represents 0 i s y := by
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  obtain ⟨t,ht⟩ := B.functions.representative 0 i y
  have reg (p : B.ringData.places.Point) : t ∈ (B.ringData.places.chart p).R := by
    have e := ht.fits le_rfl p true
    rw [Places.volume_apply,Places.factor_zero,one_mul] at e
    exact e
  have fit : B.ringData.places.fits (Rows.volume P) (basisCycle j) (B.ringData.j c * t) := by
    intro p k
    rw [Places.volume_apply,← mul_assoc]
    exact (B.ringData.places.chart p).R.mul_mem
      ((B.ringData.cartier j).vanishing c hc p) (reg p)
  obtain ⟨z,hz⟩ := (B.functions.range_iff (basis_nonneg j) _).mpr fit
  refine ⟨B.ringData.j c * t,_,⟨z,hz,rfl⟩,?_⟩
  have eq : y = c • y := by
    apply (ht.eq_iff (ht.smul c) le_rfl).mpr
    intro hi
    rw [Rows.volume_test,Pi.zero_apply,Chart.top_step,Chart.top_formula (atlas.det i),
      zpow_zero,inv_one,one_mul]
    have hi' := (B.ringData.mem_iff_vanishes hi b).mp hb
    have eb : b = 1 - c := eq_sub_iff_add_eq.mpr he
    rw [eb,map_sub,map_one] at hi'
    exact Chart.vanishes_of_eq (hi'.mul (reg (.inl ⟨i,hi⟩))) (by ring)
  have hc' := ht.smul c
  rw [← eq] at hc'
  exact hc'

end FramedOpen

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

include C in
theorem nonzero_of_disjoint (ne : i ≠ j) (dis : (E i).support ⊓ (E j).support = ⊥)
    (y : fieldH ρ f 0 (onComponent E O 0 i)) (hy : y ≠ 0) :
    ∃ x : fieldH ρ f 0 (onComponent E O (basisCycle j) i), x ≠ 0 := by
  have comax (U : X.affineOpens) : (E i).ideal U ⊔ (E j).ideal U = ⊤ := by
    have e : E i ⊔ E j = ⊤ := by
      rw [← Scheme.IdealSheafData.support_eq_bot_iff,Scheme.IdealSheafData.support_sup]
      exact dis
    change (E i ⊔ E j).ideal U = ⊤
    rw [e] <;> rfl
  obtain ⟨s,u,hs,hu⟩ := C.left.lift_comaximal (comax ⟨C.opens.U,C.opens.affineU⟩)
    (atOpen ρ f _ C.opens.U y)
  obtain ⟨t,v,ht,hv⟩ := C.right.lift_comaximal (comax ⟨C.opens.V,C.opens.affineV⟩)
    (atOpen ρ f _ C.opens.V y)
  have compat := (C.overlap.same_test ne
    (hs.restrict C.left_res.functions) (hu.restrict C.left_res.functions)
    (ht.restrict C.right_res.functions) (hv.restrict C.right_res.functions)).mpr
    ((atOpen_res ρ f _ C.opens.l y).trans (atOpen_res ρ f _ C.opens.r y).symm)
  obtain ⟨x,ex,fx⟩ := C.opens.descend (ρ := ρ) (f := f)
    (F := onComponent E O (basisCycle j) i) u v compat
  refine ⟨x,fun hx => hy ?_⟩
  rw [hx,map_zero] at ex fx
  apply C.opens.joint
  · rw [map_zero]
    exact (C.left.same_test ne hs hu (C.left.functions.represents_zero _ i)
      (C.left.functions.represents_zero _ i)).mp ex.symm
  · rw [map_zero]
    exact (C.right.same_test ne ht hv (C.right.functions.represents_zero _ i)
      (C.right.functions.represents_zero _ i)).mp fx.symm

include C in
theorem adjacent_iff_meet (o : ProjectiveLineRestrictions ρ f E M O 0) (ne : i ≠ j) :
    M.Adjacent i j ↔ (E i).support ⊓ (E j).support ≠ ⊥ := by
  constructor
  · intro edge dis
    letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O 0 i)) :=
      (components_finite_of_p1 ρ f E o 0 i le_rfl).1
    letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O (basisCycle j) i)) :=
      (components_finite_of_p1 ρ f E o _ i (basis_nonneg j)).1
    have pos : 0 < Module.finrank K (fieldH ρ f 0 (onComponent E O 0 i)) := by
      have d := (dimensions_of_p1 ρ f E o (B := 0) le_rfl i).1
      rw [Pi.zero_apply,CycleDimensions.irow_origin] at d
      change 0 < hDim ρ f 0 (onComponent E O 0 i)
      omega
    obtain ⟨y,hy⟩ := Module.finrank_pos_iff_exists_ne_zero.mp pos
    have hp : 0 < Module.finrank K (fieldH ρ f 0 (onComponent E O (basisCycle j) i)) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr (C.nonzero_of_disjoint ne dis y hy)
    change 0 < hDim ρ f 0 (onComponent E O (basisCycle j) i) at hp
    have d := (dimensions_of_p1 ρ f E o (basis_nonneg j) i).1
    have row : M.irow (basisCycle j) i = M.entry i j := by
      simp [Intersection.irow,basisCycle,mul_ite]
    rw [Pi.zero_apply,row] at d
    have h := edge.2
    omega
  · intro h
    by_contra hn
    exact h (C.disjoint_of_restrictions o i j ne hn)

end RationalPair

/-- Require only that the omitted locus contains no intersections.
No existence or choice of marked points is part of this condition. -/
def ContainsCrossings (E : ι → X.IdealSheafData) (U : X.Opens) : Prop :=
  ∀ i j, i ≠ j → ∀ x : X, x ∈ (E i).support → x ∈ (E j).support → x ∈ U

theorem ContainsCrossings.proper (h : ContainsCrossings E U.val) (ne : i ≠ j)
    (meet : (E i).support ⊓ (E j).support ≠ ⊥) :
    (E i).ideal U ⊔ (E j).ideal U ≠ ⊤ := by
  intro eq
  apply meet
  apply le_bot_iff.mp
  intro x hx
  have hxU := h i j ne x hx.1 hx.2
  have hs : x ∈ (E i ⊔ E j).support := by
    rw [Scheme.IdealSheafData.support_sup]
    exact hx
  have hz := (Scheme.IdealSheafData.mem_support_iff.mp hs) U
  have he : (1 : Γ(X,U.val)) ∈ (E i ⊔ E j).ideal U := (Ideal.eq_top_iff_one _).mp eq
  have hnot := (X.mem_zeroLocus_iff _ _).mp hz 1 he
  rw [X.basicOpen_one] at hnot
  exact (hnot hxU).elim

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.nonzero_of_disjoint
#print axioms QHD.StacksBridge.OpenCech.RationalPair.adjacent_iff_meet
#print axioms QHD.StacksBridge.OpenCech.ContainsCrossings.proper
