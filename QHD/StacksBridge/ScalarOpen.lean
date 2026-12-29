import QHD.Log.KernelMatrix
import QHD.StacksBridge.NormalOverlap
import QHD.StacksBridge.RationalPair
import QHD.StacksBridge.TangentAction

/-! # Constructing and restricting the vector field frame

Only the scalar embedding and the line frame are supplied on the open.
The field columns lie in the actual kernel. Their restrictions agree
by testing derivations on functions on the larger affine.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T S L N : X.Modules} {U W : X.affineOpens} {V : Cover X}
    [Algebra ℚ K] [CharZero K] {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}

structure ScalarOpen (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (L : X.Modules) (B : ParameterAtlas d)
    (U : X.affineOpens) where
  ringData : AffineRingData E B.atlas U
  line : AffineFrame ρ f ringData L (Rows.line d.plane)

namespace ScalarOpen

variable (R : ScalarOpen ρ f E L B U) (R' : ScalarOpen ρ f E L B W)

def Local : Prop :=
  (∀ i, (B.atlas.branch i).chart.LocalValues R.ringData.j) ∧
  (∀ C ∈ R.ringData.places.other, C.LocalValues R.ringData.j)

theorem local_res {h : W.val ≤ U.val} (e : Compatible h R.line R'.line)
    (sub : R'.ringData.places.other ⊆ R.ringData.places.other) (l : R.Local) : R'.Local := by
  have move (C : Chart d.plane) (hc : C.LocalValues R.ringData.j) :
      C.LocalValues R'.ringData.j := by
    intro z hz
    obtain ⟨s,t,ht,hi,hz'⟩ := hc z hz
    refine ⟨X.presheaf.map (homOfLE h).op s,X.presheaf.map (homOfLE h).op t,?_⟩
    rw [e.ring_res,e.ring_res]
    exact ⟨ht,hi,hz'⟩
  exact ⟨fun i => move _ (l.1 i),fun C hc => move C (l.2 C (sub hc))⟩

def framed (a : AffineFrame ρ f R.ringData S (Rows.fields d.plane)) :
    FramedOpen ρ f E (structureModule X) S L B.atlas U where
  ringData := R.ringData
  line := R.line
  fields := a
  unit := LinearEquiv.refl Γ(X,U.val) Γ(X,U.val)

variable [Algebra K Γ(X,U.val)]

theorem exists_fields (l : R.Local) (base : OverBase ρ f U.val)
    [Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val))]
    [Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val))]
    (a : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val))
    (eq : ∀ i t, t ∈ (E i).ideal U ↔ a.x i ∣ t)
    (bij : Function.Bijective a.fields) (onto : Function.Surjective a.normal)
    (inc : S ⟶ T) [CategoryTheory.Mono inc] (ex : Function.Exact (ExactSections.onRing inc U.val) a.normal) :
    ∃ c : AffineFrame ρ f R.ringData S (Rows.fields d.plane),
      a.MatchesColumns (ExactSections.onRing inc U.val) c.matrix := by
  letI : IsDomain Γ(X,U.val) := R.ringData.normal.domain
  let F : a.LocalEquations (B := B) R.ringData.places R.ringData.j := {
    scalar := R.ringData.normal.scalar
    ideal := fun i => (E i).ideal U
    cartier := R.ringData.cartier
    equation := eq
    fractions := by
      rintro (i|C)
      · exact l.1 i.val
      · exact l.2 C.val C.property }
  have sc (k : K) : R.ringData.j (algebraMap K Γ(X,U.val) k) = algebraMap K H k := by
    have e := R.line.constants k 1
    rw [smul_eq_mul,mul_one,Algebra.smul_def,mul_one] at e
    exact (congrArg (fun r : Γ(X,U.val) => R.ringData.j r) (base k).symm).trans e
  obtain ⟨m,hm⟩ := F.matrix R.ringData.normal.fraction sc bij onto
    (ExactSections.onRing inc U.val) (inj_app inc U.val) ex
  exact ⟨⟨m,fun k y => Prod.ext (R.line.constants k y.1) (R.line.constants k y.2)⟩,hm⟩

theorem compatible [Algebra K Γ(X,W.val)] {h : W.val ≤ U.val}
    (e : Compatible h R.line R'.line) (inc : S ⟶ T)
    (a : AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(N,U.val))
    (b : AffineNormal ι K Γ(X,W.val) Γ(T,W.val) Γ(N,W.val))
    (act : ActionRestricts (T := T) h a.fields b.fields)
    (c : AffineFrame ρ f R.ringData S (Rows.fields d.plane))
    (c' : AffineFrame ρ f R'.ringData S (Rows.fields d.plane))
    (hc : a.MatchesColumns (ExactSections.onRing inc U.val) c.matrix)
    (hc' : b.MatchesColumns (ExactSections.onRing inc W.val) c'.matrix) :
    CompatibleFrames h (R.framed c) (R'.framed c') := by
  refine ⟨e,⟨e.ring_res,?_⟩,⟨e.ring_res,?_⟩⟩
  · intro t
    letI : IsDomain Γ(X,U.val) := R.ringData.normal.domain
    change c'.matrix.eval (res S h (c.matrix.col t)) = c.matrix.vec t
    apply d.coordinates.vector_ext (hn := d.hn) (hf := d.nonzero) R.ringData.normal.fraction
    intro z
    let x := c.matrix.col t
    let r := X.presheaf.map (homOfLE h).op
    have ee := b.matches_all (ExactSections.onRing inc W.val) c'.matrix hc' (res S h x) (r z)
    change R'.ringData.j (b.fields (inc.app W.val (res S h x)) (r z)) =
      d.plane.action (c'.matrix.eval (res S h x)) (R'.ringData.j (r z)) at ee
    unfold r at ee
    rw [app_res,← act (inc.app U.val x) z,e.ring_res,e.ring_res] at ee
    exact ee.symm.trans (hc t z)
  · intro t
    change (R'.framed c').functions.matrix.eval
      (X.presheaf.map (homOfLE h).op (1 : Γ(X,U.val))) = (1 : H)
    rw [map_one]
    exact (R'.framed c').functions.matrix.eval_col (⟨0,by decide⟩ : Fin 1)

end ScalarOpen
end QHD.StacksBridge.OpenCech
