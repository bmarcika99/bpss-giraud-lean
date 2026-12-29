import QHD.StacksBridge.AffineResidueTests
import QHD.StacksBridge.UntwistedSymbols

/-! # Visibility of the branches follows from the projective line computation

A missed component would have zero global functions. If both opens meet
a component but their intersection misses it, the two nonzero local
units extend by zero to independent global functions. Both conclusions
contradict the existing computation of H⁰ of the structure sheaf. -/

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
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {i : ι} {t : ComponentSequences E O S L}

variable [O.IsCoherent] {M : Intersection ι} {Y : ι → EmbeddedLine ρ f}

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

theorem function_rep (W : ICycle ι) (x : fieldSections ρ f (twisted E O W) U.val) :
    B.functions.rep W x =
      B.ringData.j (B.unit ((cycleTwistι (integralCycleIdeal E W) O).app U.val x)) := by
  let c := B.unit ((cycleTwistι (integralCycleIdeal E W) O).app U.val x)
  change (∑ _ : Fin 1, B.ringData.j c • (1 : H)) = B.ringData.j c
  rw [Fin.sum_univ_one,smul_eq_mul,mul_one]

theorem unit_rep (x : fieldSections ρ f (twisted E O 0) U.val)
    (hx : (cycleTwistι (integralCycleIdeal E 0) O).app U.val x = B.unit.symm 1) :
    B.functions.rep 0 x = 1 := by
  rw [B.function_rep,hx,B.unit.apply_symm_apply,map_one]

theorem unit_ne (hi : B.ringData.places.meets i) :
    ∃ x : fieldSections ρ f (onComponent E O 0 i) U.val, x ≠ 0 := by
  obtain ⟨x,hx⟩ := at_zero_onto E O U (B.unit.symm 1)
  refine ⟨projectBranch ρ f E O 0 i U.val x,?_⟩
  intro h
  have he := (B.functions.branch_zero_iff (W := 0) le_rfl i x).mp h hi
  rw [B.unit_rep x hx,Rows.volume_test,Pi.zero_apply,Chart.top_step,atlas.det] at he
  exact atlas.proper i he

end FramedOpen

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

structure Visible (C : RationalPair ρ f E O S L atlas) (i : ι) : Prop where
  cover : C.left.ringData.places.meets i ∨ C.right.ringData.places.meets i
  common : C.left.ringData.places.meets i → C.right.ringData.places.meets i →
    C.overlap.ringData.places.meets i

theorem visible (o : ComponentTwists Y E M O 0) (i : ι) : C.Visible i := by
  have d := (dimensions_of_p1 ρ f E o.restrictions (B := 0) le_rfl i).1
  rw [Pi.zero_apply,CycleDimensions.irow_origin] at d
  have hd : Module.finrank K (fieldH ρ f 0 (onComponent E O 0 i)) = 1 := by
    change hDim ρ f 0 (onComponent E O 0 i) = 1
    omega
  letI : FiniteDimensional K (fieldH ρ f 0 (onComponent E O 0 i)) :=
    (components_finite_of_p1 ρ f E o.restrictions 0 i le_rfl).1
  constructor
  · by_contra h
    obtain ⟨a,b⟩ := not_or.mp h
    have hp : 0 < Module.finrank K (fieldH ρ f 0 (onComponent E O 0 i)) :=
      by rw [hd]; exact Nat.zero_lt_one
    obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
    apply hx
    apply C.opens.joint
    · rw [map_zero]
      exact C.left.functions.missing (W := 0) le_rfl a _
    · rw [map_zero]
      exact C.right.functions.missing (W := 0) le_rfl b _
  · intro a b
    by_contra h
    obtain ⟨x,hx⟩ := C.left.unit_ne a
    obtain ⟨y,hy⟩ := C.right.unit_ne b
    let T := onComponent E O 0 i
    have hz (v w : fieldSections ρ f T C.opens.over) : v = w :=
      (C.overlap.functions.missing (W := 0) le_rfl h v).trans
        (C.overlap.functions.missing (W := 0) le_rfl h w).symm
    obtain ⟨p,hp,ep⟩ := C.opens.descend (ρ := ρ) (f := f) (F := T) x 0 (hz _ _)
    obtain ⟨q,_,eq⟩ := C.opens.descend (ρ := ρ) (f := f) (F := T) 0 y (hz _ _)
    have hn : p ≠ 0 := by
      intro he
      rw [he,map_zero] at hp
      exact hx hp.symm
    obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := K) p hn).mp hd q
    rw [← hc,map_smul,ep,smul_zero] at eq
    exact hy eq.symm

/-- On a meeting open we can test equality of global sections at any
effective twist. The opposite restriction is detected on the overlap. -/
theorem detect_left (v : C.Visible i) (hW : 0 ≤ W) (a : C.left.ringData.places.meets i) :
    Function.Injective (atOpen ρ f (onComponent E O W i) C.opens.U) := by
  intro x y he
  apply C.opens.joint he
  apply C.right_res.functions.branch_injective hW (v.common a)
  rw [atOpen_res,atOpen_res]
  exact (atOpen_res ρ f _ C.opens.l x).symm.trans
    ((congrArg (restrict ρ f _ C.opens.l) he).trans (atOpen_res ρ f _ C.opens.l y))

theorem detect_right (v : C.Visible i) (hW : 0 ≤ W) (b : C.right.ringData.places.meets i) :
    Function.Injective (atOpen ρ f (onComponent E O W i) C.opens.V) := by
  intro x y he
  refine C.opens.joint ?_ he
  apply C.left_res.functions.branch_injective hW (fun a => v.common a b)
  rw [atOpen_res,atOpen_res]
  exact (atOpen_res ρ f _ C.opens.r x).symm.trans
    ((congrArg (restrict ρ f _ C.opens.r) he).trans (atOpen_res ρ f _ C.opens.r y))

end RationalPair

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.unit_ne
#print axioms QHD.StacksBridge.OpenCech.RationalPair.visible
#print axioms QHD.StacksBridge.OpenCech.RationalPair.detect_left
#print axioms QHD.StacksBridge.OpenCech.RationalPair.detect_right
