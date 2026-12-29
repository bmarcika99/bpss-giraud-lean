import QHD.StacksBridge.LogAdjunction
import QHD.StacksBridge.AffineTwistSections
import QHD.Log.KernelMatrix

/-! # One global pairing for the two affine charts

The product of the component ideals represents the negative of the
reduced divisor class. Picard cancellation gives a single isomorphism
from the log line tensored with the canonical sheaf to this ideal.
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
open Stacks.Divisors

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

namespace Reduced

abbrev ideal (E : ι → X.IdealSheafData) : X.IdealSheafData := ∏ i, E i

abbrev sheaf (E : ι → X.IdealSheafData) : X.Modules :=
  cycleTwist (ideal E) (structureModule X)

abbrev inclusion (E : ι → X.IdealSheafData) : sheaf E ⟶ structureModule X :=
  cycleTwistι (ideal E) (structureModule X)

abbrev tensor (L F : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.presheaf,Presheaf.isSheaf_of_isSheaf_comp _ X.presheaf
      (forget₂ CommRingCat RingCat) X.ringCatIsSheaf⟩).obj L).obj F

theorem divisor_class (D : CartierConfiguration Y E M) :
    ∃ h : IsEffectiveCartierDivisor (ideal E),
      @Stacks.Divisors.picardClass X (ideal E) h = D.cycleClass (fun _ => 1) := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  have aux (s : Finset ι) :
      ∃ h : IsEffectiveCartierDivisor (∏ i ∈ s, E i),
        @Stacks.Divisors.picardClass X (∏ i ∈ s, E i) h =
          ∑ i ∈ s, divisorClasses E D.cartier i := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty,Scheme.IdealSheafData.one_eq_top,Finset.sum_empty]
      exact ⟨inferInstance,Stacks.Divisors.picardClass_top⟩
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      obtain ⟨hs,he⟩ := ih
      letI : IsEffectiveCartierDivisor (E i) := D.cartier i
      letI : IsEffectiveCartierDivisor (∏ k ∈ s, E k) := hs
      refine ⟨inferInstance,?_⟩
      rw [Stacks.Divisors.picardClass_mul,he] <;> rfl
  simpa only [ideal,CartierConfiguration.cycleClass,one_zsmul] using aux Finset.univ

theorem pairing (D : CartierConfiguration Y E M)
    (inv : InvertibleLine (canonicalTwo (resolutionOver ρ f))) :
    Nonempty (tensor (D.logLine inv) (canonicalTwo (resolutionOver ρ f)) ≅ sheaf E) := by
  let F := canonicalTwo (resolutionOver ρ f)
  let L := D.logLine inv
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F := inv
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L := D.logLine_inv inv
  have ht : InvertibleLine (tensor L F) :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatIsSheaf L F
  obtain ⟨hc,he⟩ := divisor_class D
  letI : IsEffectiveCartierDivisor (ideal E) := hc
  have eq : X.picardClass (tensor L F) ht = negativeTwistPicardClass (ideal E) := by
    refine (X.picardClass_tensorSheaf L F (D.logLine_inv inv) inv ht).symm.trans ?_
    change X.picardClass (D.logLine inv) (D.logLine_inv inv) +
      X.picardClass (canonicalTwo (resolutionOver ρ f)) inv = _
    rw [D.logLine_class,negativeTwistPicardClass_eq_neg,he]
    unfold CartierConfiguration.anticanonicalLogClass
    abel
  obtain ⟨a⟩ := (X.picardClass_eq_iff (tensor L F) (cartierNegativeTwist (ideal E)) ht
    (isInvertible_negativeTwist_picard (ideal E))).mp eq
  exact ⟨a ≪≫ (idealNegativeIso (ideal E)).symm⟩

variable [(structureModule X).IsCoherent]

theorem qc (E : ι → X.IdealSheafData) : (sheaf E).IsQuasicoherent := by
  letI : (structureModule X).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  exact Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple
    (ideal E) 1 (structureModule X)

abbrev image (E : ι → X.IdealSheafData) (U : X.Opens) :
    Γ(sheaf E,U) →ₗ[Γ(X,U)] Γ(X,U) :=
  ExactSections.onRing (inclusion E) U

theorem image_res {U W : X.Opens} (h : W ≤ U) (s : Γ(sheaf E,U)) :
    image E W (res (sheaf E) h s) = X.presheaf.map (homOfLE h).op (image E U s) :=
  PresheafOfModules.naturality_apply (inclusion E).val (homOfLE h).op s

theorem image_iff (U : X.affineOpens) (x : ι → Γ(X,U.val))
    (eq : ∀ i t, t ∈ (E i).ideal U ↔ x i ∣ t) (b : Γ(X,U.val)) :
    (∃ s, image E U.val s = b) ↔ (∏ i, x i) ∣ b := by
  letI : (structureModule X).IsQuasicoherent :=
    _root_.isQuasicoherent_of_isCoherent _
  have prod (s : Finset ι) :
      (∏ i ∈ s, E i).ideal U = Ideal.span {∏ i ∈ s, x i} := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.prod_empty]; simp
    | @insert i s hi ih =>
      have ei : (E i).ideal U = Ideal.span {x i} := by
        ext t
        exact (eq i t).trans Ideal.mem_span_singleton.symm
      rw [Finset.prod_insert hi,Finset.prod_insert hi,← Ideal.span_singleton_mul_span_singleton]
      exact congrArg₂ (· * ·) ei ih
  refine (affine_multiple (F := structureModule X) (ideal E) U b).trans ?_
  change b ∈ (ideal E).ideal U * (⊤ : Ideal Γ(X,U.val)) ↔ _
  rw [Ideal.mul_top,ideal,prod,Ideal.mem_span_singleton]

theorem divide (U : X.affineOpens) [IsDomain Γ(X,U.val)] (x : ι → Γ(X,U.val))
    (eq : ∀ i t, t ∈ (E i).ideal U ↔ x i ∣ t) (hr : (∏ i, x i) ≠ 0) :
    ∃ e : Γ(sheaf E,U.val) ≃ₗ[Γ(X,U.val)] Γ(X,U.val),
      ∀ s, image E U.val s = (∏ i, x i) * e s := by
  have ex := image_iff U x eq
  obtain ⟨g,hg⟩ := AffineNormal.divide_linear (image E U.val) hr
    (fun s => (ex _).mp ⟨s,rfl⟩)
  have bij : Function.Bijective g := by
    constructor
    · intro s t h
      have inj : Function.Injective (image E U.val) :=
        inj_app (cycleTwistι (ideal E) (structureModule X)) U.val
      apply inj
      rw [hg,hg,h]
    · intro t
      obtain ⟨s,hs⟩ := (ex ((∏ i, x i) * t)).mpr ⟨t,rfl⟩
      exact ⟨s,mul_left_cancel₀ hr ((hg s).symm.trans hs)⟩
  exact ⟨LinearEquiv.ofBijective g bij,hg⟩

end Reduced
end QHD.StacksBridge.OpenCech
