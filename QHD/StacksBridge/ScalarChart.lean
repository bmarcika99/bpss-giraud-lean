import QHD.StacksBridge.AffineVolume
import QHD.StacksBridge.ScalarOpen
import QHD.StacksBridge.EquationClass

/-! # Constructing the rational line matrix on one affine

The chart records the embedding of functions, its action on constants
and the descriptions of the divisorial local rings by fractions.
It has no input concerning sections of a line bundle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {L : X.Modules} {U W : X.affineOpens} {V : Cover X}
    {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}

structure ScalarChart (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (B : ParameterAtlas d) (U : X.affineOpens) where
  ringData : AffineRingData E B.atlas U
  constants : ∀ k, ringData.j (scalars X U.val (baseRingHom A f (ρ k))) = algebraMap K H k
  exceptional : ∀ i, (B.atlas.branch i).chart.LocalValues ringData.j
  ordinary : ∀ C ∈ ringData.places.other, C.LocalValues ringData.j

namespace ScalarChart

def ofOpen (R : ScalarOpen ρ f E L B U) (l : R.Local) : ScalarChart ρ f E B U where
  ringData := R.ringData
  constants k := by
    have e := R.line.constants k 1
    rw [smul_eq_mul,mul_one,Algebra.smul_def,mul_one] at e
    exact e
  exceptional := l.1
  ordinary := l.2

variable (R : ScalarChart ρ f E B U)

def restrict (S : AffineRingData E B.atlas W) (h : W.val ≤ U.val)
    (ring : ∀ z, S.j (X.presheaf.map (homOfLE h).op z) = R.ringData.j z)
    (sub : S.places.other ⊆ R.ringData.places.other) : ScalarChart ρ f E B W := by
  have move (C : Chart d.plane) (hc : C.LocalValues R.ringData.j) :
      C.LocalValues S.j := by
    intro z hz
    obtain ⟨s,t,ht,hi,hz'⟩ := hc z hz
    refine ⟨X.presheaf.map (homOfLE h).op s,X.presheaf.map (homOfLE h).op t,?_⟩
    rw [ring,ring]
    exact ⟨ht,hi,hz'⟩
  refine ⟨S,?_,fun i => move _ (R.exceptional i),fun C hc => move C (R.ordinary C (sub hc))⟩
  intro k
  have e (s : Γ(X,⊤)) :
      X.presheaf.map (homOfLE h).op (scalars X U.val s) = scalars X W.val s := by
    change X.presheaf.map (homOfLE h).op
      (X.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op s) = _
    rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl
  rw [← e,ring,R.constants]

def principal (G : ∀ i, ComponentEquation E i U) :
    Volume.PrincipalData B R.ringData.places R.ringData.j (fun i => (G i).x) where
  scalar := R.ringData.normal.scalar
  ideal := fun i => (E i).ideal U
  cartier := R.ringData.cartier
  equation := fun i => (G i).ideal
  fractions := by
    rintro (i|C)
    · exact R.exceptional i.val
    · exact R.ordinary C.val C.property

theorem «over» [Algebra K Γ(X,U.val)] (base : OverBase ρ f U.val) (k : K) :
    R.ringData.j (algebraMap K Γ(X,U.val) k) = algebraMap K H k :=
  (congrArg (fun r : Γ(X,U.val) => R.ringData.j r) (base k).symm).trans (R.constants k)

variable (inv : InvertibleLine (canonicalTwo (resolutionOver ρ f)))
    (ev : Reduced.tensor L (canonicalTwo (resolutionOver ρ f)) ≅ Reduced.sheaf E)

def Represents (c : AffineFrame ρ f R.ringData L (Rows.line d.plane)) : Prop :=
  ∀ s a b, R.ringData.j (AffineVolume.value (resolutionOver ρ f) inv ev U.val s a b) =
    c.matrix.eval s * Volume.jacobian d.coordinates (R.ringData.j a) (R.ringData.j b)

variable [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
    (resolutionOver ρ f).relativeDifferentials 2]

theorem exists_frame [NeZero (2 : K)] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    (G : ∀ i, ComponentEquation E i U) :
    ∃ c : AffineFrame ρ f R.ringData L (Rows.line d.plane), R.Represents inv ev c := by
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  letI : IsDomain Γ(X,U.val) := R.ringData.normal.domain
  letI : (resolutionOver ρ f).relativeDifferentials.IsQuasicoherent :=
    Tangent.cotangent_qc (resolutionOver ρ f)
  have base : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base U.property
  letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
  letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
  let P := R.principal G
  have nz : (∏ i, (G i).x) ≠ 0 := by
    intro e
    apply P.nonzero
    change R.ringData.j (∏ i, (G i).x) = 0
    rw [e,map_zero]
  obtain ⟨g,hg⟩ := AffineVolume.bivectors ρ f inv ev U base (fun i => (G i).x)
    (fun i => (G i).ideal) nz
  obtain ⟨m,hm⟩ := P.matrix R.ringData.normal.fraction (R.over base) g
  have sc (k : K) (y : H) :
      R.ringData.j (scalars X U.val (baseRingHom A f (ρ k))) • y = k • y := by
    rw [R.constants,smul_eq_mul,Algebra.smul_def]
  refine ⟨⟨m,sc⟩,?_⟩
  intro s a b
  rw [hg]
  exact hm s a b

theorem compatible [NeZero (2 : K)] (S : ScalarChart ρ f E B W) (h : W.val ≤ U.val)
    (ring : ∀ z, S.ringData.j (X.presheaf.map (homOfLE h).op z) = R.ringData.j z)
    {c : AffineFrame ρ f R.ringData L (Rows.line d.plane)}
    {c' : AffineFrame ρ f S.ringData L (Rows.line d.plane)}
    (hc : R.Represents inv ev c) (hc' : S.Represents inv ev c') : Compatible h c c' := by
  letI : Algebra K Γ(X,U.val) := sectionAlgebra ρ f U.val
  letI : IsDomain Γ(X,U.val) := R.ringData.normal.domain
  have base : OverBase ρ f U.val := sectionAlgebra_overBase ρ f U.val
  obtain ⟨hf,hp⟩ := Tangent.finite_projective ρ f base U.property
  letI : Module.Finite Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hf
  letI : Module.Projective Γ(X,U.val) (KaehlerDifferential K Γ(X,U.val)) := hp
  refine ⟨ring,?_⟩
  intro t
  rw [← c.matrix.eval_col t]
  apply Volume.detect R.ringData.normal.fraction (R.over base) d.coordinates
  intro a b
  have e := hc' (res L h (c.matrix.col t))
    (X.presheaf.map (homOfLE h).op a) (X.presheaf.map (homOfLE h).op b)
  rw [AffineVolume.value_res,ring,ring,ring,hc (c.matrix.col t) a b] at e
  exact e.symm

end ScalarChart
end QHD.StacksBridge.OpenCech
