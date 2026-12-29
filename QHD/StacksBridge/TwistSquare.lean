import QHD.StacksBridge.AffineIsoDescent
import QHD.StacksBridge.BranchProduct
import QHD.StacksBridge.LineShift

/-! # The product square on one affine open

A comparison of the one-component ideal with a projective twist
transports an identification of either horizontal term to the other.
Pointwise multiplication makes the two directions compatible with
restriction, even if the affine generators were chosen independently. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {r : Rows P H} {B : AffineRingData E atlas U} {B' : AffineRingData E atlas U'}
    {i j : ι}

namespace AffineFrame.BranchProduct

variable [O.IsCoherent] [F.IsCoherent] {Y : EmbeddedLine ρ f}
    {o : AffineFrame ρ f B O (Rows.volume P)} {c : AffineFrame ρ f B F r}
    {o' : AffineFrame ρ f B' O (Rows.volume P)} {c' : AffineFrame ρ f B' F r}
    {q n : ℤ}

variable (m : BranchProduct o c W i j)
    (a₁ : onComponent E O (basisCycle j) i ≅ Y.push q)

def Square (e : Γ(onComponent E F W i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push n,U.val))
    (d : Γ(onComponent E F (bump W j) i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push (q+n),U.val)) : Prop :=
  ∀ y x (p : Y.patch U.val),
    Y.value (q+n) U.val (d (m.mul y x)) p =
      Y.value q U.val (sectionsIso a₁ U.val y) p * Y.value n U.val (e x) p

/-- The factor on the source side corresponding to a chosen homogeneous generator. -/
private theorem generator (s : Y.Shift U.val q n) :
    ∃ y : Γ(onComponent E O (basisCycle j) i,U.val),
      sectionsIso a₁ U.val y = s.gen ∧
        ∀ z : Γ(onComponent E O (basisCycle j) i,U.val), ∃ b : Γ(X,U.val), z = b • y := by
  obtain ⟨y,hy⟩ := (sectionsIso a₁ U.val).surjective s.gen
  refine ⟨y,hy,?_⟩
  intro z
  obtain ⟨b,hb⟩ := s.cyclic (sectionsIso a₁ U.val z)
  refine ⟨b,(sectionsIso a₁ U.val).injective ?_⟩
  rw [map_smul,hy,hb]

private theorem square_of_generator (s : Y.Shift U.val q n)
    (y : Γ(onComponent E O (basisCycle j) i,U.val))
    (hy : sectionsIso a₁ U.val y = s.gen)
    (gen : ∀ z : Γ(onComponent E O (basisCycle j) i,U.val), ∃ b : Γ(X,U.val), z = b • y)
    (e : Γ(onComponent E F W i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push n,U.val))
    (d : Γ(onComponent E F (bump W j) i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push (q+n),U.val))
    (he : ∀ x, d (m.mul y x) = s.equiv (e x)) : m.Square a₁ e d := by
  intro z x p
  obtain ⟨b,rfl⟩ := gen z
  rw [m.smul_left,map_smul,he,map_smul,hy]
  exact Y.value_smul_mul b s.gen (e x) (s.equiv (e x)) p (s.product _ _)

theorem forward (hW : 0 ≤ W) (h : Y.InChart U.val)
    (e : Γ(onComponent E F W i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push n,U.val)) :
    ∃ d : Γ(onComponent E F (bump W j) i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push (q+n),U.val),
      m.Square a₁ e d := by
  obtain ⟨s⟩ := Y.shift_exists U.property h q n
  obtain ⟨y,hy,gen⟩ := generator a₁ s
  let l := LinearEquiv.ofBijective (m.mul y) (m.bijective hW y gen)
  refine ⟨l.symm.trans (e.trans s.equiv),m.square_of_generator a₁ s y hy gen e _ ?_⟩
  intro x
  exact congrArg (fun z => s.equiv (e z)) (l.symm_apply_apply x)

theorem backward (hW : 0 ≤ W) (h : Y.InChart U.val)
    (d : Γ(onComponent E F (bump W j) i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push (q+n),U.val)) :
    ∃ e : Γ(onComponent E F W i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push n,U.val),
      m.Square a₁ e d := by
  obtain ⟨s⟩ := Y.shift_exists U.property h q n
  obtain ⟨y,hy,gen⟩ := generator a₁ s
  let l := LinearEquiv.ofBijective (m.mul y) (m.bijective hW y gen)
  refine ⟨l.trans (d.trans s.equiv.symm),m.square_of_generator a₁ s y hy gen _ d ?_⟩
  intro x
  exact (s.equiv.apply_symm_apply (d (m.mul y x))).symm

variable {m a₁} {m' : BranchProduct o' c' W i j}

/-- Cancelling the first factor is legitimate also after restricting to
the overlap. Its value stays a unit at every point there. -/
theorem Square.natural_iff {l : U'.val ≤ U.val} (ho : Compatible l o o')
    (hc : Compatible l c c') (hW : 0 ≤ W) (h : Y.InChart U.val)
    {e : Γ(onComponent E F W i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push n,U.val)}
    {d : Γ(onComponent E F (bump W j) i,U.val) ≃ₗ[Γ(X,U.val)] Γ(Y.push (q+n),U.val)}
    {e' : Γ(onComponent E F W i,U'.val) ≃ₗ[Γ(X,U'.val)] Γ(Y.push n,U'.val)}
    {d' : Γ(onComponent E F (bump W j) i,U'.val) ≃ₗ[Γ(X,U'.val)] Γ(Y.push (q+n),U'.val)}
    (sq : m.Square a₁ e d) (sq' : m'.Square a₁ e' d') :
    (∀ x, res (Y.push n) l (e x) = e' (res (onComponent E F W i) l x)) ↔
      (∀ z, res (Y.push (q+n)) l (d z) =
        d' (res (onComponent E F (bump W j) i) l z)) := by
  obtain ⟨s⟩ := Y.shift_exists U.property h q n
  obtain ⟨y,hy,gen⟩ := generator a₁ s
  have point (x : Γ(onComponent E F W i,U.val)) (p : Y.patch U'.val) :
      Y.value (q+n) U'.val (res (Y.push (q+n)) l (d (m.mul y x))) p =
        Y.value (q+n) U'.val
          (d' (res (onComponent E F (bump W j) i) l (m.mul y x))) p ↔
      Y.value n U'.val (res (Y.push n) l (e x)) p =
        Y.value n U'.val (e' (res (onComponent E F W i) l x)) p := by
    rw [m.natural m' ho hc,sq' _ _ p,sectionsIso_res,Y.value_res,sq _ _ _,Y.value_res,
      Y.value_res,hy]
    exact (s.unit ⟨p.val,l p.property⟩).mul_right_inj
  constructor
  · intro hn z
    obtain ⟨x,rfl⟩ := (m.bijective hW y gen).2 z
    apply Y.value_ext
    intro p
    exact (point x p).mpr (congrArg (fun v => Y.value n U'.val v p) (hn x))
  · intro hd x
    apply Y.value_ext
    intro p
    exact (point x p).mp (congrArg (fun v => Y.value (q+n) U'.val v p) (hd (m.mul y x)))

end AffineFrame.BranchProduct
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AffineFrame.BranchProduct.forward
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.BranchProduct.backward
#print axioms QHD.StacksBridge.OpenCech.AffineFrame.BranchProduct.Square.natural_iff
