import QHD.StacksBridge.SectionsAtZero
import QHD.StacksBridge.AffineComponentLifts

/-! # The kernel of restriction to a single component

Use the cokernel of the actual ideal multiple. Affine vanishing gives a
linear splitting over K. The order criterion for its kernel does not use
the splitting and also covers opens disjoint from the component. -/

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

abbrev branchπ (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i : ι) :
    twisted E F W ⟶ onComponent E F W i :=
  cokernel.π (C := X.Modules)
    (cycleTwistι (integralCycleIdeal E (basisCycle i)) (twisted E F W))

abbrev projectBranch (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i : ι) (U : X.Opens) :=
  sectionMap ρ f U (branchπ E F W i)

theorem atOpen_branch (i : ι) (U : X.Opens) (x : fieldH ρ f 0 (twisted E F W)) :
    atOpen ρ f (onComponent E F W i) U (restriction ρ f E F W (basisCycle i) x) =
      projectBranch ρ f E F W i U (atOpen ρ f (twisted E F W) U x) :=
  atOpen_map ρ f U (branchπ E F W i) x

theorem restrict_branch {U V : X.Opens} (h : U ≤ V) (i : ι)
    (x : fieldSections ρ f (twisted E F W) V) :
    projectBranch ρ f E F W i U (restrict ρ f (twisted E F W) h x) =
      restrict ρ f (onComponent E F W i) h (projectBranch ρ f E F W i V x) :=
  app_res (branchπ E F W i) h x

theorem projectBranch_onto (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (i : ι) (U : X.affineOpens) :
    Function.Surjective (projectBranch ρ f E F W i U.val) := by
  let T := twisted E F W
  let I := integralCycleIdeal E (basisCycle i)
  letI : T.IsQuasicoherent := twisted_qc E F W
  letI : (cycleTwist I T).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 T
  have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I T)
  exact lift_affine he U.property

theorem branch_split (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (W : ICycle ι) (i : ι) (U : X.affineOpens) :
    ∃ l : fieldSections ρ f (onComponent E F W i) U.val →ₗ[K]
        fieldSections ρ f (twisted E F W) U.val,
      ∀ y, projectBranch ρ f E F W i U.val (l y) = y := by
  obtain ⟨l,hl⟩ := (projectBranch ρ f E F W i U.val).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (projectBranch_onto ρ f E F W i U))
  exact ⟨l,fun y => LinearMap.congr_fun hl y⟩

variable [F.IsCoherent]

theorem branch_kernel (i : ι) {U : X.Opens} (x : fieldSections ρ f (twisted E F W) U) :
    projectBranch ρ f E F W i U x = 0 ↔
      x ∈ (twistFlag ρ f E F W U).cut (basisCycle i) := by
  let m := cycleTwistι (integralCycleIdeal E (basisCycle i)) (twisted E F W)
  exact exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) m) U x

namespace AffineFrame

variable {B : AffineRingData E atlas U} (c : AffineFrame ρ f B F r)

theorem at_meeting (hW : 0 ≤ W) (x : fieldSections ρ f (twisted E F W) U.val)
    (i : ι) (hi : B.places.meets i) :
    Rows.test r (atlas.branch i).chart (W i) (c.rep W x) :=
  ((B.places.fits_iff r W _).mp ((c.range_iff hW _).mp ⟨x,rfl⟩)).1 i hi

theorem branch_zero_iff (hW : 0 ≤ W) (i : ι)
    (x : fieldSections ρ f (twisted E F W) U.val) :
    projectBranch ρ f E F W i U.val x = 0 ↔
      (B.places.meets i → Rows.test r (atlas.branch i).chart (W i + 1) (c.rep W x)) := by
  rw [branch_kernel,c.order_iff hW (basis_nonneg i)]
  constructor
  · intro h hi
    simpa only [basisCycle_same] using h i hi
  · intro h k hk
    by_cases e : k = i
    · subst k
      rw [basisCycle_same]
      exact h hk
    · rw [basisCycle_other e,add_zero]
      exact c.at_meeting hW x k hk

theorem branch_eq_iff (hW : 0 ≤ W) (i : ι)
    (x y : fieldSections ρ f (twisted E F W) U.val) :
    projectBranch ρ f E F W i U.val x = projectBranch ρ f E F W i U.val y ↔
      (B.places.meets i →
        Rows.test r (atlas.branch i).chart (W i + 1) (c.rep W x - c.rep W y)) := by
  rw [← sub_eq_zero,← map_sub,c.branch_zero_iff hW,map_sub]

end AffineFrame

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.branch_split
#print axioms QHD.StacksBridge.OpenCech.branch_kernel
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.branch_eq_iff
