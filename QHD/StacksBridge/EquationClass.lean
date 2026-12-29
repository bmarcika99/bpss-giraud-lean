import QHD.StacksBridge.DualGenerators
import QHD.StacksBridge.CartierComponents
import QHD.StacksBridge.NormalQuasicoherence

/-! # The class of an equation in the conormal line

Use one global identification of Iᵢ/Iᵢ² with the twist of degree
−Eᵢ². The same choice is used on every open. Multiplying the
equation by a function multiplies its class by that function.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T : X.Modules} {U V : X.affineOpens} {i : ι}

open Stacks.Algebraization

structure ComponentEquation (E : ι → X.IdealSheafData) (i : ι) (U : X.affineOpens) where
  x : Γ(X,U.val)
  ideal : ∀ t, t ∈ (E i).ideal U ↔ x ∣ t

namespace ComponentEquation

variable (e : ComponentEquation E i U)

def restrictTo (h : V.val ≤ U.val) : ComponentEquation E i V where
  x := X.presheaf.map (homOfLE h).op e.x
  ideal t := by
    have he : (E i).ideal U = Ideal.span {e.x} := by
      ext s
      rw [e.ideal,Ideal.mem_span_singleton]
    rw [← (E i).map_ideal' (U := V) (V := U) (homOfLE h).op,he,
      Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] <;> rfl

theorem multiple (e' : ComponentEquation E i U) :
    ∃ b : Γ(X,U.val), e'.x = b * e.x := by
  obtain ⟨b,hb⟩ := (e.ideal e'.x).mp ((e'.ideal _).mpr (dvd_refl _))
  exact ⟨b,hb.trans (mul_comm _ _)⟩

abbrev inclusion (E : ι → X.IdealSheafData) (i : ι) :=
  cycleTwistι (integralCycleIdeal E (basisCycle i)) (structureModule X)

def lift : Γ(twisted E (structureModule X) (basisCycle i),U.val) := by
  have hx : e.x ∈ (integralCycleIdeal E (basisCycle i)).ideal U := by
    rw [ideal_basis]
    exact (e.ideal _).mpr (dvd_refl _)
  rw [← idealModule_obj_affine] at hx
  exact ⟨e.x,hx⟩

theorem lift_apply : (inclusion E i).app U.val e.lift = e.x := rfl

theorem lift_generates (s : Γ(twisted E (structureModule X) (basisCycle i),U.val)) :
    ∃ b : Γ(X,U.val), s = b • e.lift := by
  have hs : (inclusion E i).app U.val s ∈ (integralCycleIdeal E (basisCycle i)).ideal U := by
    rw [← idealModule_obj_affine]
    exact s.property
  have hm : (inclusion E i).app U.val s ∈ (E i).ideal U := by
    exact (congrArg (fun I : X.IdealSheafData => (inclusion E i).app U.val s ∈ I.ideal U)
      (ideal_basis E i)).mp hs
  obtain ⟨b,hb⟩ := (e.ideal _).mp hm
  refine ⟨b,inj_app (inclusion E i) U.val ?_⟩
  rw [Scheme.Modules.Hom.app_smul,e.lift_apply]
  exact hb.trans (mul_comm _ _)

variable {n : ℤ} {Z : EmbeddedLine ρ f}
    (a : onComponent E (structureModule X) (basisCycle i) i ≅ Z.push n)

def conormal : Γ(Z.push n,U.val) :=
  sectionsIso a U.val ((branchπ E (structureModule X) (basisCycle i) i).app U.val e.lift)

theorem conormal_generates [(structureModule X).IsCoherent] (s : Γ(Z.push n,U.val)) :
    ∃ b : Γ(X,U.val), s = b • e.conormal a := by
  obtain ⟨r,hr⟩ := (sectionsIso a U.val).surjective s
  let T := twisted E (structureModule X) (basisCycle i)
  let I := integralCycleIdeal E (basisCycle i)
  letI : T.IsQuasicoherent := twisted_qc E (structureModule X) (basisCycle i)
  letI : (cycleTwist I T).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 T
  have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I T)
  have onto : Function.Surjective ((branchπ E (structureModule X) (basisCycle i) i).app U.val) :=
    lift_affine he U.property
  obtain ⟨t,ht⟩ := onto r
  obtain ⟨b,hb⟩ := e.lift_generates t
  exact ⟨b,by rw [← hr,← ht,hb,Scheme.Modules.Hom.app_smul,map_smul] <;> rfl⟩

theorem conormal_restrict (h : V.val ≤ U.val) :
    (e.restrictTo (V := V) h).conormal a = res (Z.push n) h (e.conormal a) := by
  have hl : (e.restrictTo (V := V) h).lift =
      res (twisted E (structureModule X) (basisCycle i)) h e.lift := by
    apply inj_app (inclusion E i) V.val
    rw [app_res,(e.restrictTo (V := V) h).lift_apply,e.lift_apply] <;> rfl
  unfold conormal
  rw [hl,app_res,sectionsIso_res]

theorem conormal_change {e' : ComponentEquation E i U} {b : Γ(X,U.val)}
    (hb : e'.x = b * e.x) : e'.conormal a = b • e.conormal a := by
  have hl : e'.lift = b • e.lift := by
    apply inj_app (inclusion E i) U.val
    rw [e'.lift_apply,Scheme.Modules.Hom.app_smul,e.lift_apply]
    exact hb
  unfold conormal
  rw [hl,Scheme.Modules.Hom.app_smul,map_smul]

end ComponentEquation

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.ComponentEquation.conormal_generates
#print axioms QHD.StacksBridge.OpenCech.ComponentEquation.conormal_restrict
#print axioms QHD.StacksBridge.OpenCech.ComponentEquation.conormal_change
