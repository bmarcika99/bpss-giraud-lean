import QHD.StacksBridge.ForestQuotient

/-! # Exactness of normalization on affine sections

The affine order test computes the intersection of the branch kernels.
The forest lifting theorem gives the converse at the middle term.
All section spaces are actual affine sections of the indicated sheaves. -/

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

open QHD.Algebra

namespace Forest

variable {B : AffineRingData E atlas U} {M : Intersection ι}

abbrev Piece (D : ICycle ι) := {i : ι // 0 < D i}

def PairLift (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι)
    (U : X.affineOpens) (i j : ι)
    (x : Γ(onComponent E F W i,U.val)) (y : Γ(onComponent E F W j,U.val)) : Prop :=
  ∃ z, branch E F W U i z = x ∧ branch E F W U j z = y

variable [F.IsCoherent]

theorem crossing_iff (i j : ι) (x y : Γ(twisted E F W,U.val)) :
    PairLift E F W U i j (branch E F W U i x) (branch E F W U j y) ↔
      x-y ∈ (E i).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val)) ⊔
        (E j).ideal U • (⊤ : Submodule Γ(X,U.val) Γ(twisted E F W,U.val)) := by
  unfold PairLift
  rw [pair_lift_iff (branch E F W U),branch_kernel,branch_kernel]

theorem πD_zero (c : AffineFrame ρ f B F r) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (x : Γ(twisted E F W,U.val)) :
    (πD E F W D).app U.val x = 0 ↔
      ∀ j, B.places.meets j → Rows.test r (atlas.branch j).chart (W j + D j) (c.rep W x) := by
  let m := cycleTwistι (integralCycleIdeal E D) (twisted E F W)
  have he : (πD E F W D).app U.val x = 0 ↔ x ∈ (twistFlag ρ f E F W U.val).cut D :=
    exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) m) U.val x
  exact he.trans (c.order_iff hW hD x)

/-- A reduced union is detected by its components. The same assertion
would fail on a nonreduced cycle. -/
theorem affine_detect (c : AffineFrame ρ f B F r) (hW : 0 ≤ W) (d : ReducedBlock D)
    (x y : Γ(onCycle E F W D,U.val))
    (h : ∀ i : Piece D, (toPiece E F W d.effective i.property).app U.val x =
      (toPiece E F W d.effective i.property).app U.val y) : x = y := by
  apply sub_eq_zero.mp
  obtain ⟨z,hz⟩ := πD_onto E F W D U (x-y)
  rw [← hz]
  apply (πD_zero c hW d.effective z).mpr
  intro j hj
  rcases d j with e|e
  · rw [e,add_zero]
    exact ((B.places.fits_iff _ _ _).mp ((c.range_iff hW _).mp ⟨z,rfl⟩)).1 j hj
  · have hi : 0 < D j := by omega
    have hu : (πD E F W (basisCycle j)).app U.val z = 0 := by
      rw [← piece_apply (U := U) d.effective hi,hz]
      exact (map_sub ((toPiece E F W d.effective hi).app U.val).hom x y).trans
        (sub_eq_zero.mpr (h ⟨j,hi⟩))
    rw [e]
    simpa only [basisCycle_same] using (πD_zero c hW (basis_nonneg j) z).mp hu j hj

theorem affine_glue (d : ReducedBlock D) (forest : LeafPeelable M.Adjacent)
    (sep : Separated E M U)
    (y : ∀ i : Piece D, Γ(onComponent E F W i.val,U.val))
    (pair : ∀ i j : Piece D, M.Adjacent i.val j.val →
      PairLift E F W U i.val j.val (y i) (y j)) :
    ∃ x : Γ(onCycle E F W D,U.val), ∀ i : Piece D,
      (toPiece E F W d.effective i.property).app U.val x = y i := by
  classical
  let s := Finset.univ.filter (fun j => 0 < D j)
  let a : ∀ j : ι, Γ(onComponent E F W j,U.val) :=
    fun j => if hj : 0 < D j then y ⟨j,hj⟩ else 0
  have hp : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j →
      ∃ z, branch E F W U i z = a i ∧ branch E F W U j z = a j := by
    intro i hi j hj e
    have u := (Finset.mem_filter.mp hi).2
    have v := (Finset.mem_filter.mp hj).2
    simp only [a,dif_pos u,dif_pos v]
    exact pair ⟨i,u⟩ ⟨j,v⟩ e
  have onto (i : ι) : Function.Surjective (branch E F W U i) :=
    πD_onto E F W (basisCycle i) U
  obtain ⟨z,hz⟩ := forest_lifting (branch E F W U) forest (separatedAway sep F W) onto s a hp
  refine ⟨(πD E F W D).app U.val z,?_⟩
  intro i
  rw [piece_apply (U := U)]
  have he := hz i.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.property⟩)
  change branch E F W U i.val z = y i
  simpa only [a,dif_pos i.property] using he

theorem affine_pair (d : ReducedBlock D) (x : Γ(onCycle E F W D,U.val)) (i j : Piece D) :
    PairLift E F W U i.val j.val
      ((toPiece E F W d.effective i.property).app U.val x)
      ((toPiece E F W d.effective j.property).app U.val x) := by
  obtain ⟨z,rfl⟩ := πD_onto E F W D U x
  exact ⟨z,(piece_apply (U := U) d.effective i.property z).symm,
    (piece_apply (U := U) d.effective j.property z).symm⟩

end Forest

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.crossing_iff
#print axioms QHD.StacksBridge.OpenCech.Forest.affine_detect
#print axioms QHD.StacksBridge.OpenCech.Forest.affine_glue
#print axioms QHD.StacksBridge.OpenCech.Forest.affine_pair
