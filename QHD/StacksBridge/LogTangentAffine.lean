import QHD.StacksBridge.LogTangentKernel
import QHD.StacksBridge.RelativeTangentClosedSections
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.MapDifferenceDerivationSheaf

/-! # The conormal criterion for a local vector field

On an affine open the classes of sections of the defining ideal exhaust
the sections of the conormal sheaf. Evaluating the geometric derivative
on these classes detects preservation of the ideal in both directions.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.AlgebraicGeometry.RegularIdealSheaf
open Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.ConormalSequenceRight
open scoped ModuleCat.Algebra

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 550000

universe u

namespace QHD.StacksBridge.LogTangent

open OpenCech

variable {X Z S : Scheme.{u}}

/-- Quasi-coherence for the sectionwise kernel used to define the conormal sheaf. -/
theorem closedIdeal_qc (i : Z ⟶ X) [IsClosedImmersion i] :
    ((definingIdealOfHom i).toSheafOfModules : X.Modules).IsQuasicoherent := by
  let a : structureModule X ⟶ (Scheme.Modules.pushforward i).obj (structureModule Z) :=
    _root_.SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
  let e : ((definingIdealOfHom i).toSheafOfModules : X.Modules) ≅ kernel a :=
    _root_.SheafOfModules.Submodule.kerIsoKernel a
  letI : ((Scheme.Modules.pushforward i).obj (structureModule Z)).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      i (structureModule Z)
  exact (_root_.SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    e.symm (Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel a)

/-- Affine surjectivity of the closed-immersion unit for a quasi-coherent module. -/
theorem affineUnit_surjective (i : Z ⟶ X) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Surjective (fibreUnitSection i F U) := by
  letI : ((Scheme.Modules.pullback i).obj F).IsQuasicoherent := inferInstance
  let G := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj F)
  letI : G.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.AffinePushforward.pushforward_isQuasicoherent_of_isAffineHom
      i ((Scheme.Modules.pullback i).obj F)
  let a : F ⟶ G := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app F
  letI : Epi a := Stacks.ClosedImmersion.epi_unit_app i F
  letI : (kernel a).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.QcohLimits.isQuasicoherent_kernel a
  let C := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have he : C.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.kernelSequence_exact a) inferInstance inferInstance
  exact lift_affine he hU

/-- On an affine open, testing a predicate on the image of the conormal
differential amounts to testing it on the differentials of ideal sections.
The transport of opens comes from the canonical closed factor of the immersion. -/
theorem conormalDifferential_affine_test (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U)
    (P : Γ((Scheme.Modules.pullback i).obj p.relativeDifferentials,i ⁻¹ᵁ U) → Prop) :
    (∀ z : Γ((conormalSheaf i : Z.Modules),i ⁻¹ᵁ U),
      P (Scheme.Modules.Hom.app (conormalDifferential i p) (i ⁻¹ᵁ U) z)) ↔
    ∀ x : Γ(X,U), (i.app U).hom x = 0 →
      P (fibreUnitSection i p.relativeDifferentials U (p.universalRelativeDerivation.d x)) := by
  let j := i.coborderRange.ι
  let W := j ⁻¹ᵁ U
  let V := i ⁻¹ᵁ U
  let T := i.liftCoborder ⁻¹ᵁ W
  let J : i.coborderRange.toScheme.Modules := (definingIdeal i).toSheafOfModules
  let C : Z.Modules := conormalSheaf i
  let N := (Scheme.Modules.pullback i).obj p.relativeDifferentials
  let c : C ⟶ N := conormalDifferential i p
  have he : T = V := congrArg (fun m : Z ⟶ X => m ⁻¹ᵁ U) i.liftCoborder_ι
  have hj : U ≤ j.opensRange := by
    have hc : i.coborderRange = ⊤ :=
      TopologicalSpace.Opens.ext i.isClosedEmbedding.isClosed_range.coborder_eq
    intro x _
    have hx : x ∈ i.coborderRange := by rw [hc]; exact TopologicalSpace.Opens.mem_top _
    exact ⟨⟨x,hx⟩,rfl⟩
  have hk (x : Γ(X,U)) :
      (i.liftCoborder.app W).hom ((j.app U).hom x) = 0 ↔ (i.app U).hom x = 0 := by
    have h := congrArg (fun m : Γ(X,U) ⟶ Γ(Z,T) => m.hom x)
      (Scheme.Hom.congr_app i.liftCoborder_ι U)
    constructor
    · intro hx
      have hz : (Z.presheaf.map (eqToHom he).op).hom ((i.app U).hom x) = 0 :=
        h.symm.trans hx
      exact Stacks.Thickenings.presheaf_map_injective (eqToHom he).op (eqToHom he.symm).op
        (hz.trans (map_zero _).symm)
    · intro hx
      exact h.trans ((congrArg (Z.presheaf.map (eqToHom he).op).hom hx).trans
        (map_zero (Z.presheaf.map (eqToHom he).op).hom))
  have hd (x : Γ(X,U)) (s : Γ(J,W)) (hs : (j.app U).hom x = s.val) :
      c.app V (res C he.ge (fibreUnitSection i.liftCoborder J W s)) =
        fibreUnitSection i p.relativeDifferentials U (p.universalRelativeDerivation.d x) := by
    have hc : (Scheme.Modules.pullbackPushforwardAdjunction i.liftCoborder).unit.app J ≫
        (Scheme.Modules.pushforward i.liftCoborder).map c = conormalDifferentialTranspose i p :=
      conormalComparison_comp_conormalDifferential i p
    have h₁ : c.app T (fibreUnitSection i.liftCoborder J W s) =
        (conormalDerivation i p).d (X := op W) s.val :=
      congrArg (fun g : J ⟶ (Scheme.Modules.pushforward i.liftCoborder).obj N =>
        g.app W s) hc
    have h₂ : res N he.ge ((conormalDerivation i p).d (X := op W) ((j.app U).hom x)) =
        fibreUnitSection i p.relativeDifferentials U (p.universalRelativeDerivation.d x) :=
      Stacks.Thickenings.map_conormalDerivation_d_app i p U he.ge x
    rw [hs] at h₂
    exact (app_res c he.ge _).trans ((congrArg (res N he.ge) h₁).trans h₂)
  constructor
  · intro h x hx
    let s : Γ(J,W) := ⟨(j.app U).hom x,(hk x).2 hx⟩
    exact (congrArg P (hd x s rfl)).mp (h _)
  · intro h z
    letI : J.IsQuasicoherent := closedIdeal_qc i.liftCoborder
    letI : IsIso (j.app U) := j.isIso_app U hj
    obtain ⟨s,hs⟩ := affineUnit_surjective i.liftCoborder J
      (hU.preimage_of_isOpenImmersion j hj) (res C he.le z)
    obtain ⟨x,hx⟩ := (ConcreteCategory.bijective_of_isIso (j.app U)).2 s.val
    have hx₀ : (i.app U).hom x = 0 := (hk x).1
      ((congrArg (i.liftCoborder.app W).hom hx).trans s.property)
    have hz : res C he.ge (fibreUnitSection i.liftCoborder J W s) = z :=
      (congrArg (res C he.ge) hs).trans ((res_res C he.ge he.le z).trans
        (Stacks.Thickenings.module_map_self (Z := Z) (M := C) (he.ge.trans he.le) z))
    exact (congrArg P ((congrArg (c.app V) hz.symm).trans (hd x s hx))).mpr (h x hx₀)

/-- The geometric normal derivative on an affine open vanishes precisely
when the vector field preserves the kernel on that open. -/
theorem normalDerivativeMap_affine_iff (i : Z ⟶ X) [IsClosedImmersion i] (p : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) (t : Γ(relativeTangentSheaf p,U)) :
    (normalDerivativeMap p i).app U t = 0 ↔
      ∀ x : Γ(X,U), (i.app U).hom x = 0 →
        (i.app U).hom (tangentEvaluation p U t (p.universalRelativeDerivation.d x)) = 0 := by
  let V := i ⁻¹ᵁ U
  let M := p.relativeDifferentials
  let N := (Scheme.Modules.pullback i).obj M
  let C : Z.Modules := conormalSheaf i
  let c : C ⟶ N := conormalDifferential i p
  let J : i.coborderRange.toScheme.Modules := (definingIdeal i).toSheafOfModules
  letI : J.IsQuasicoherent := closedIdeal_qc i.liftCoborder
  letI : C.IsQuasicoherent :=
    inferInstanceAs (((Scheme.Modules.pullback i.liftCoborder).obj J).IsQuasicoherent)
  let e := affineDualSections C (hU.preimage i)
  let v : Γ(dualSheaf C,V) := (normalDerivativeMap p i).app U t
  let b : (Scheme.Modules.pullback i).obj (dualSheaf M) ⟶ dualSheaf N :=
    Stacks.Chow.pullbackDualMap i M
  let w : Γ(dualSheaf N,V) := b.app V (fibreUnitSection i (dualSheaf M) U t)
  let ψ := dualPairing N w (Over.mk (𝟙 V))
  have he (z : Γ(C,V)) : e v z = ψ (c.app V z) :=
    dualPairing_dualMap c w (Over.mk (𝟙 V)) z
  have htest : v = 0 ↔ ∀ z : Γ(C,V), ψ (c.app V z) = 0 := by
    constructor
    · intro hv z
      rw [← he, hv, map_zero, LinearMap.zero_apply]
    · intro hz
      apply e.injective
      rw [map_zero]
      exact LinearMap.ext (fun z => (he z).trans (hz z))
  have heval (m : Γ(M,U)) : ψ (fibreUnitSection i M U m) =
      (i.app U).hom (tangentEvaluation p U t m) :=
    (Stacks.Chow.pullbackDualMap_eval i M V
      (fibreUnitSection i (dualSheaf M) U t) (fibreUnitSection i M U m)).trans
        (Stacks.Chow.pullbackEvaluation_unit_tmul i M U t m)
  refine htest.trans ((conormalDifferential_affine_test i p hU (fun m => ψ m = 0)).trans ?_)
  refine forall_congr' fun x => imp_congr Iff.rfl ?_
  have hx := heval (p.universalRelativeDerivation.d x)
  exact ⟨fun h => hx.symm.trans h, fun h => hx.trans h⟩

variable {K : Type u} [Field K]

/-- On a component chart the test uses the given ideal sheaf datum. -/
theorem normalDerivativeMap_subscheme_iff (p : X ⟶ Spec (.of K))
    (E : X.IdealSheafData) (U : X.affineOpens) (t : Γ(tangentSheaf p,U.val)) :
    (normalDerivativeMap p E.subschemeι).app U.val t = 0 ↔
      ∀ x ∈ E.ideal U, Tangent.pair p U.val t (Tangent.diff p U.val x) ∈ E.ideal U := by
  have mem (x : Γ(X,U.val)) : x ∈ E.ideal U ↔ (E.subschemeι.app U.val).hom x = 0 := by
    have hi : E.subschemeι.ker.ideal U = E.ideal U :=
      congrArg (fun J : X.IdealSheafData => J.ideal U) (Scheme.IdealSheafData.ker_subschemeι E)
    rw [← hi, E.subschemeι.ker_apply, RingHom.mem_ker]
  refine (normalDerivativeMap_affine_iff E.subschemeι p U.property t).trans ?_
  exact forall_congr' fun x => imp_congr (mem x).symm (mem _).symm

end QHD.StacksBridge.LogTangent
