import QHD.StacksBridge.ComponentExactH0

/-! # The component arrows are linear over the affine coordinate ring

Use the graph criteria on arbitrary representatives. Multiplying an
equation in the branch ideal by a regular coefficient preserves it.
This also covers the case where the branch misses the open. -/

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


theorem AffineFrame.rep_smul_ring {D : AffineRingData E atlas U}
    (c : AffineFrame ρ f D F r) (W : ICycle ι) (d : Γ(X,U.val)) (x : Γ(twisted E F W,U.val)) :
    c.rep W (d • x) = D.j d • c.rep W x := by
  let m := cycleTwistι (integralCycleIdeal E W) F
  change c.matrix.eval (m.app U.val (d • x)) = D.j d • c.matrix.eval (m.app U.val x)
  rw [Scheme.Modules.Hom.app_smul,c.matrix.eval_smul]

namespace FramedOpen
variable (B : FramedOpen ρ f E O S L atlas U)

theorem scale_fields (C : Chart P) (d : Γ(X,U.val)) (x : Γ(twisted E S W,U.val)) :
    C.left (W i) (B.fields.rep W (d • x)) =
      C.left (W i) (B.fields.rep W x) * B.ringData.j d ∧
    C.right (W i) (B.fields.rep W (d • x)) =
      C.right (W i) (B.fields.rep W x) * B.ringData.j d := by
  rw [B.fields.rep_smul_ring]
  let a := B.ringData.j d
  let v := B.fields.rep W x
  have e (Z : Derivation K H H) :
      Chart.coeff P Z (a • v) = Chart.coeff P Z v * a := by
    change Z P.ξ * (a*v.1) + Z P.η * (a*v.2) = (Z P.ξ * v.1 + Z P.η * v.2) * a
    ring
  exact ⟨by unfold Chart.left; rw [e C.X,mul_assoc],
    by unfold Chart.right; rw [e C.Y,mul_assoc]⟩

private theorem scale_normal (d : Γ(X,U.val)) (x : Γ(twisted E S W,U.val))
    (y : Γ(twisted E O W,U.val)) (h : B.NormalResidue W i x y) :
    B.NormalResidue W i (d • x) (d • y) := by
  intro hi
  let C := (atlas.branch i).chart
  have hc : B.ringData.j d ∈ C.R := B.ringData.normal.regular d (.inl ⟨i,hi⟩)
  obtain ⟨a,b⟩ := h hi
  obtain ⟨l,r⟩ := B.scale_fields (i := i) C d x
  rw [l,r,B.functions.rep_smul_ring,smul_eq_mul]
  refine ⟨a.mul hc,Chart.vanishes_of_eq (b.mul hc) ?_⟩
  unfold Chart.top
  ring

variable {B} [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

/-- Use the native section-ring action before changing to `fieldSections`. -/
private abbrev ringScale (F : X.Modules) (T : X.Opens) (d : Γ(X,T)) (x : Γ(F,T)) :
    Γ(F,T) := d • x

theorem Inclusion.ring_smul (j : B.Inclusion W i) (d : Γ(X,U.val))
    (y : Γ(onComponent E O W i,U.val)) :
    j.map (d • y : Γ(onComponent E O W i,U.val)) =
      ringScale (onComponent E S W i) U.val d (j.map y) := by
  obtain ⟨w,hw⟩ : ∃ w : Γ(twisted E O W,U.val), (branchπ E O W i).app U.val w = y :=
    projectBranch_onto ρ f E O W i U y
  subst y
  obtain ⟨x,hx⟩ : ∃ x : Γ(twisted E S W,U.val), (branchπ E S W i).app U.val x =
      j.map ((branchπ E O W i).app U.val w) :=
    projectBranch_onto ρ f E S W i U _
  have hs := B.scale_normal d x w ((j.graph x w).mp hx)
  calc
    _ = j.map ((branchπ E O W i).app U.val (d • w)) :=
      congrArg (fun z : Γ(onComponent E O W i,U.val) => j.map z)
        (Scheme.Modules.Hom.app_smul (branchπ E O W i) d w).symm
    _ = (branchπ E S W i).app U.val (d • x) :=
      ((j.graph (d • x : Γ(twisted E S W,U.val))
        (d • w : Γ(twisted E O W,U.val))).mpr hs).symm
    _ = ringScale (onComponent E S W i) U.val d ((branchπ E S W i).app U.val x) :=
      Scheme.Modules.Hom.app_smul (branchπ E S W i) d x
    _ = _ := congrArg (ringScale (onComponent E S W i) U.val d) hx

theorem Tangent.ring_smul (q : B.Tangent W i) (d : Γ(X,U.val))
    (y : Γ(onComponent E S W i,U.val)) :
    q.map (d • y : Γ(onComponent E S W i,U.val)) =
      ringScale (onComponent E L W i) U.val d (q.map y) := by
  obtain ⟨x,hx⟩ : ∃ x : Γ(twisted E S W,U.val), (branchπ E S W i).app U.val x = y :=
    projectBranch_onto ρ f E S W i U y
  subst y
  obtain ⟨w,hw⟩ : ∃ w : Γ(twisted E L W,U.val), (branchπ E L W i).app U.val w =
      q.map ((branchπ E S W i).app U.val x) :=
    projectBranch_onto ρ f E L W i U _
  have ht := (q.graph (d • x : Γ(twisted E S W,U.val))
    (d • w : Γ(twisted E L W,U.val))).mpr (by
      intro hi
      let C := (atlas.branch i).chart
      have hc : B.ringData.j d ∈ C.R := B.ringData.normal.regular d (.inl ⟨i,hi⟩)
      apply Chart.vanishes_of_eq (((q.graph x w).mp hw.symm hi).mul hc)
      rw [(B.scale_fields (i := i) C d x).1,B.line.rep_smul_ring,smul_eq_mul]
      unfold Chart.scalar
      ring)
  calc
    _ = q.map ((branchπ E S W i).app U.val (d • x)) :=
      congrArg (fun z : Γ(onComponent E S W i,U.val) => q.map z)
        (Scheme.Modules.Hom.app_smul (branchπ E S W i) d x).symm
    _ = (branchπ E L W i).app U.val (d • w) := ht
    _ = ringScale (onComponent E L W i) U.val d ((branchπ E L W i).app U.val w) :=
      Scheme.Modules.Hom.app_smul (branchπ E L W i) d w
    _ = _ := congrArg (ringScale (onComponent E L W i) U.val d) hw

def Inclusion.overRing (j : B.Inclusion W i) :
    Γ(onComponent E O W i,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E S W i,U.val) where
  toFun x := j.map x
  map_add' x y := map_add j.map x y
  map_smul' d x := j.ring_smul d x

def Tangent.overRing (q : B.Tangent W i) :
    Γ(onComponent E S W i,U.val) →ₗ[Γ(X,U.val)] Γ(onComponent E L W i,U.val) where
  toFun x := q.map x
  map_add' x y := map_add q.map x y
  map_smul' d x := q.ring_smul d x

end FramedOpen
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Inclusion.ring_smul
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Tangent.ring_smul
