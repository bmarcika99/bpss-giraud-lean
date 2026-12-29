import QHD.StacksBridge.AffineTwistSections
import QHD.StacksBridge.NormalPlaces
import QHD.Log.FrameMatrix

/-! # Rational sections of the actual twisted sheaf

We construct the untwisted generic-fibre map from two finite splittings.
We derive both extension from rational coefficients and the cut criterion
for the actual section space. The latter needs no test at ordinary primes. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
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

structure AffineRingData (E : ι → X.IdealSheafData) (atlas : Atlas P a)
    (U : X.affineOpens) where
  places : Places atlas
  visible : ∀ i, places.meets i ↔ ∃ x : X, x ∈ U.val ∧ x ∈ (E i).support
  j : Γ(X,U.val) →+* H
  normal : NormalPlaces places j
  cartier : ∀ i, places.Cartier j i ((E i).ideal U)

theorem AffineRingData.compute (B : AffineRingData E atlas U) (hD : 0 ≤ D) :
    B.places.Computes B.j D ((integralCycleIdeal E D).ideal U) := by
  refine B.normal.scalar.cycles (fun T => (integralCycleIdeal E T).ideal U)
    (fun i => (E i).ideal U) ?_ ?_ B.cartier D hD
  · rw [integralCycleIdeal_zero] <;> rfl
  · intro T i hT
    unfold bump
    rw [integralCycleIdeal_bump E T hT i] <;> rfl

/-- The base compatibility is just the action of constants through the
structure morphism. The matrix is independent of the twist. -/
structure AffineFrame (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (B : AffineRingData E atlas U) (F : X.Modules) (r : Rows P V) where
  matrix : B.places.FrameMatrix B.j Γ(F,U.val) r
  constants : ∀ (k : K) (y : V),
    B.j (scalars X U.val (baseRingHom A f (ρ k))) • y = k • y

namespace AffineFrame
variable {B : AffineRingData E atlas U} (c : AffineFrame ρ f B F r)

def generic : fieldSections ρ f F U.val →ₗ[K] V where
  toFun x := c.matrix.eval x
  map_add' x y := map_add c.matrix.eval x y
  map_smul' k x := (c.matrix.eval_smul (scalars X U.val (baseRingHom A f (ρ k))) x).trans
    (c.constants k _)

theorem injective : Function.Injective c.generic :=
  c.matrix.injective B.normal.injective

def rep (W : ICycle ι) : fieldSections ρ f (twisted E F W) U.val →ₗ[K] V :=
  c.generic.comp (sectionMap ρ f U.val (cycleTwistι (integralCycleIdeal E W) F))

theorem inj (W : ICycle ι) : Function.Injective (c.rep W) :=
  c.injective.comp (inj_app (cycleTwistι (integralCycleIdeal E W) F) U.val)

variable [F.IsCoherent]

/-- Every rational tuple passing the local tests lifts to a section of
the sheaf multiple itself. -/
theorem range_iff (hW : 0 ≤ W) (y : V) :
    (∃ x, c.rep W x = y) ↔ B.places.fits r W y := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  rw [← c.matrix.dual.image_iff (B.compute hW)]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨(cycleTwistι (integralCycleIdeal E W) F).app U.val x,
      (affine_multiple (F := F) (integralCycleIdeal E W) U _).mp ⟨x,rfl⟩,rfl⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨z,hz⟩ := (affine_multiple (F := F) (integralCycleIdeal E W) U x).mpr hx
    refine ⟨z,?_⟩
    exact (congrArg c.generic hz).trans he

theorem lift_unique (hW : 0 ≤ W) (y : V) (hy : B.places.fits r W y) :
    ∃! x, c.rep W x = y := by
  obtain ⟨x,hx⟩ := (c.range_iff hW y).mpr hy
  exact ⟨x,hx,fun z hz => c.inj W (hz.trans hx.symm)⟩

theorem cut_iff (hW : 0 ≤ W) (hD : 0 ≤ D)
    (x : fieldSections ρ f (twisted E F W) U.val) :
    x ∈ (twistFlag ρ f E F W U.val).cut D ↔ B.places.fits r (W+D) (c.rep W x) := by
  rw [cut_twist hW hD,← c.range_iff (add_nonneg hW hD)]
  apply exists_congr
  intro y
  constructor
  · intro e
    exact congrArg c.generic e
  · intro e
    exact c.injective e

theorem away (hW : 0 ≤ W) (x : fieldSections ρ f (twisted E F W) U.val) :
    ∀ C ∈ B.places.other, Rows.test r C 0 (c.rep W x) :=
  ((B.places.fits_iff r W _).mp ((c.range_iff hW _).mp ⟨x,rfl⟩)).2

theorem order_iff (hW : 0 ≤ W) (hD : 0 ≤ D)
    (x : fieldSections ρ f (twisted E F W) U.val) :
    x ∈ (twistFlag ρ f E F W U.val).cut D ↔
      ∀ i, B.places.meets i → Rows.test r (atlas.branch i).chart (W i + D i) (c.rep W x) := by
  rw [c.cut_iff hW hD,B.places.fits_iff]
  exact ⟨And.left,fun h => ⟨h,c.away hW x⟩⟩

end AffineFrame
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineRingData.compute
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.lift_unique
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.order_iff
