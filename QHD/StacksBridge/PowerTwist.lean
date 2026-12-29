import QHD.StacksBridge.PowerClasses
import QHD.StacksBridge.AffineIsoDescent

/-! # Ideal multiples of an invertible module

Compute the multiple using the pairing with its inverse. Each local
comparison is uniquely determined by the pairing into the ideal,
so the comparisons descend independently of the local equation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

variable {I : X.IdealSheafData}
abbrev idealLine (I : X.IdealSheafData) := cycleTwist I (structureModule X)

theorem ideal_qc [(structureModule X).IsQuasicoherent] (I : X.IdealSheafData) :
    (idealLine I).IsQuasicoherent :=
  Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 _

theorem scalar_divide [(structureModule X).IsQuasicoherent] (I : X.IdealSheafData)
    (U : X.affineOpens) [IsDomain Γ(X,U.val)] (x : Γ(X,U.val)) (nx : x ≠ 0)
    (hx : I.ideal U = Ideal.span {x}) :
    ∃ d : Γ(idealLine I,U.val) ≃ₗ[Γ(X,U.val)] Γ(X,U.val), ∀ s,
      (cycleTwistι I (structureModule X)).app U.val s = x * d s := by
  let m : Γ(idealLine I,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val) :=
    ExactSections.onRing (cycleTwistι I (structureModule X)) U.val
  have he (t : Γ(X,U.val)) : (∃ z, m z = t) ↔ x ∣ t := by
    refine (image_iff (F := structureModule X) I U x hx t).trans ?_
    exact ⟨fun ⟨a,h⟩ => ⟨a,h.symm⟩,fun ⟨a,h⟩ => ⟨a,h.symm⟩⟩
  obtain ⟨d,hd⟩ := AffineNormal.divide_linear m nx (fun s => (he _).mp ⟨s,rfl⟩)
  have bij : Function.Bijective d := by
    constructor
    · intro a b h
      have inj : Function.Injective m := inj_app (cycleTwistι I (structureModule X)) U.val
      apply inj
      rw [hd,hd,h]
    · intro t
      obtain ⟨s,hs⟩ := (he (x * t)).mpr ⟨t,rfl⟩
      exact ⟨s,mul_left_cancel₀ nx ((hd s).symm.trans hs)⟩
  exact ⟨LinearEquiv.ofBijective d bij,hd⟩

theorem hom_ext_res [J.IsQuasicoherent] [G.IsQuasicoherent] (h : W.val ≤ U.val)
    (m n : Γ(J,W.val) →ₗ[Γ(X,W.val)] Γ(G,W.val))
    (e : ∀ t, m (res J h t) = n (res J h t)) : m = n := by
  obtain ⟨a,ha⟩ := OpenAction.extend (F := J) (G := G) U.property 0
  obtain ⟨b,hb⟩ := OpenAction.extend (F := J) (G := G) W.property (m - n)
  have d := a.agree b U.property h (fun t => by
    rw [hb,ha,LinearMap.sub_apply,e,sub_self,LinearMap.zero_apply]
    exact (map_zero (res G h).hom).symm) W.val le_rfl
  apply sub_eq_zero.mp
  apply LinearMap.ext
  intro t
  rw [← hb,← d]
  obtain ⟨c,hc⟩ := OpenAction.extend (F := J) (G := G) W.property 0
  have eq := a.agree c U.property h (fun t => by
    rw [hc,ha,LinearMap.zero_apply,LinearMap.zero_apply]
    exact (map_zero (res G h).hom).symm) W.val le_rfl
  rw [eq,hc] <;> rfl

variable (j : InvertibleLine J)
    (ev : Reduced.tensor F J ≅ structureModule X)
    (evI : Reduced.tensor L J ≅ idealLine I)

def Agrees (U : X.affineOpens)
    (e : Γ(L,U.val) ≃ₗ[Γ(X,U.val)] Γ(cycleTwist I F,U.val)) : Prop :=
  ∀ s t, LinePairing.pair j ev U.val ((cycleTwistι I F).app U.val (e s)) t =
    (cycleTwistι I (structureModule X)).app U.val (LinePairing.pair j evI U.val s t)

variable [J.IsQuasicoherent] [(structureModule X).IsQuasicoherent] [F.IsQuasicoherent]

theorem local_twist (U : X.affineOpens) [IsDomain Γ(X,U.val)]
    (x : Γ(X,U.val)) (nx : x ≠ 0) (hx : I.ideal U = Ideal.span {x}) :
    ∃ e, Agrees j ev evI U e := by
  letI := ideal_qc I
  obtain ⟨d,hd⟩ := scalar_divide I U x nx hx
  let q := LinePairing.affine j ev U.property
  let p := LinePairing.affine j evI U.property
  let a := p.trans ((LinearEquiv.arrowCongr (LinearEquiv.refl Γ(X,U.val) Γ(J,U.val)) d).trans q.symm)
  let m := ExactSections.onRing (cycleTwistι I F) U.val
  have hinj : Function.Injective m := inj_app (cycleTwistι I F) U.val
  have lift (z : Γ(F,U.val)) : ∃ t, m t = x • z :=
    (image_iff (F := F) I U x hx _).mpr ⟨z,rfl⟩
  choose v hv using lift
  let b : Γ(F,U.val) →ₗ[Γ(X,U.val)] Γ(cycleTwist I F,U.val) := {
    toFun := v
    map_add' := by intro y z; apply hinj; rw [map_add,hv,hv,hv,smul_add]
    map_smul' := by
      intro c y
      apply hinj
      change m (v (c • y)) = m (c • v y)
      rw [map_smul,hv,hv,smul_comm] }
  have bij : Function.Bijective b := by
    constructor
    · intro y z e
      have he : x • y = x • z := (hv y).symm.trans ((congrArg m e).trans (hv z))
      apply q.injective
      apply LinearMap.ext
      intro t
      apply mul_left_cancel₀ nx
      have e' := congrArg (fun w => q w t) he
      simp only [map_smul,LinearMap.smul_apply] at e'
      exact e'
    · intro t
      obtain ⟨z,hz⟩ := (image_iff (F := F) I U x hx _).mp ⟨t,rfl⟩
      exact ⟨z,hinj ((hv z).trans hz)⟩
  refine ⟨a.trans (LinearEquiv.ofBijective b bij),?_⟩
  intro s t
  change q (m (v (a s))) t = (cycleTwistι I (structureModule X)).app U.val (p s t)
  rw [hv,map_smul,LinearMap.smul_apply,hd]
  have e : q (a s) t = d (p s t) := by
    let c' := (LinearEquiv.arrowCongr (LinearEquiv.refl Γ(X,U.val) Γ(J,U.val)) d) (p s)
    let c : Γ(J,U.val) →ₗ[Γ(X,U.val)] Γ(structureModule X,U.val) := c'
    have he : q (a s) = c := q.apply_symm_apply c
    exact congrArg (fun g : Γ(J,U.val) →ₗ[Γ(X,U.val)] Γ(structureModule X,U.val) => g t) he
  rw [e] <;> rfl

theorem twist_res (h : W.val ≤ U.val) {a b} (ha : Agrees j ev evI U a)
    (hb : Agrees j ev evI W b) (s : Γ(L,U.val)) :
    res (cycleTwist I F) h (a s) = b (res L h s) := by
  apply inj_app (cycleTwistι I F) W.val
  apply (LinePairing.affine j ev W.property).injective
  apply hom_ext_res (J := J) (G := structureModule X) h
  intro t
  change LinePairing.pair j ev W.val
    ((cycleTwistι I F).app W.val (res (cycleTwist I F) h (a s))) (res J h t) =
    LinePairing.pair j ev W.val ((cycleTwistι I F).app W.val (b (res L h s))) (res J h t)
  rw [app_res,LinePairing.pair_res,ha,hb,LinePairing.pair_res,app_res]

end QHD.StacksBridge.OpenCech.Pluri
