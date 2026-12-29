import QHD.StacksBridge.LinePairing
import QHD.StacksBridge.DivisorialCartier
import QHD.StacksBridge.EquationProduct

/-! # Picard classes of effective cycles and their equations -/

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

open Stacks.Divisors

theorem unit_inv (X : Scheme.{u}) : InvertibleLine (structureModule X) :=
  Stacks.SheafOfModules.isInvertible_unit X.presheaf X.ringCatIsSheaf

theorem unit_class (X : Scheme.{u}) :
    X.picardClass (structureModule X) (unit_inv X) = 0 :=
  Stacks.SheafOfModules.picardClass_zero X.presheaf X.ringCatIsSheaf

theorem representative (c : X.picardGroup) :
    ∃ L : X.Modules, ∃ l : InvertibleLine L, X.picardClass L l = c :=
  Stacks.SheafOfModules.exists_picardClass_eq X.presheaf X.ringCatIsSheaf c

theorem tensor_iso (l : InvertibleLine L) (a : InvertibleLine F) (b : InvertibleLine G)
    (e : X.picardClass L l + X.picardClass F a = X.picardClass G b) :
    Nonempty (Reduced.tensor L F ≅ G) := by
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L := l
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf F := a
  have t : InvertibleLine (Reduced.tensor L F) :=
    Stacks.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatIsSheaf L F
  exact (X.picardClass_eq_iff _ _ t b).mp ((X.picardClass_tensorSheaf L F l a t).symm.trans e)

theorem dual_exists (a : InvertibleLine F) :
    ∃ J : X.Modules, ∃ j : InvertibleLine J,
      X.picardClass J j = -X.picardClass F a ∧
      Nonempty (Reduced.tensor J F ≅ structureModule X) := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  obtain ⟨J,j,hj⟩ := representative (X := X) (-X.picardClass F a)
  exact ⟨J,j,hj,tensor_iso j a (unit_inv X) (by rw [hj,unit_class,neg_add_cancel])⟩

theorem qc [IsLocallyNoetherian X] (a : InvertibleLine F) : F.IsQuasicoherent :=
  letI : F.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ F a
  _root_.isQuasicoherent_of_isCoherent _

theorem cycle_class (D : CartierConfiguration Y E M) (T : ICycle ι) (ht : 0 ≤ T) :
    ∃ h : IsEffectiveCartierDivisor (integralCycleIdeal E T),
      @Stacks.Divisors.picardClass X (integralCycleIdeal E T) h = D.cycleClass T := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  refine induction_by_bumps (fun B => ∃ h : IsEffectiveCartierDivisor (integralCycleIdeal E B),
    @Stacks.Divisors.picardClass X (integralCycleIdeal E B) h = D.cycleClass B) ?_ ?_ T ht
  · rw [integralCycleIdeal_zero,Scheme.IdealSheafData.one_eq_top]
    refine ⟨inferInstance,?_⟩
    rw [Stacks.Divisors.picardClass_top]
    simp [CartierConfiguration.cycleClass]
  · rintro B i hb ⟨h,e⟩
    have hc : D.cycleClass (bump B i) = divisorClasses E D.cartier i + D.cycleClass B := by
      rw [bump_eq_add_basis]
      simp [CartierConfiguration.cycleClass,add_zsmul,Finset.sum_add_distrib,basisCycle,
        ite_smul,add_comm]
    have hi : integralCycleIdeal E (bump B i) = E i * integralCycleIdeal E B :=
      integralCycleIdeal_bump E B hb i
    rw [hi,hc]
    letI : IsEffectiveCartierDivisor (E i) := D.cartier i
    letI : IsEffectiveCartierDivisor (integralCycleIdeal E B) := h
    refine ⟨inferInstance,?_⟩
    rw [Stacks.Divisors.picardClass_mul,e] <;> rfl

theorem ideal_class (D : CartierConfiguration Y E M) (T : ICycle ι) (ht : 0 ≤ T) :
    ∃ a : InvertibleLine (twisted E (structureModule X) T),
      X.picardClass _ a = -D.cycleClass T := by
  obtain ⟨h,e⟩ := cycle_class D T ht
  let I := integralCycleIdeal E T
  letI : IsEffectiveCartierDivisor I := h
  letI : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf
      (cartierNegativeTwist I) := isInvertible_negativeTwist_picard I
  have a : InvertibleLine (twisted E (structureModule X) T) :=
    Stacks.SheafOfModules.isInvertible_of_iso _ _ (idealNegativeIso I).symm
  refine ⟨a,((X.picardClass_eq_iff _ _ a (isInvertible_negativeTwist_picard I)).mpr
    ⟨idealNegativeIso I⟩).trans ?_⟩
  exact (negativeTwistPicardClass_eq_neg I).trans (congrArg Neg.neg e)

def generator (g : ∀ i, ComponentEquation E i U) (T : ICycle ι) : Γ(X,U.val) :=
  equationProduct (fun i => (g i).x) T

theorem principal (g : ∀ i, ComponentEquation E i U) (T : ICycle ι) (ht : 0 ≤ T) :
    (integralCycleIdeal E T).ideal U = Ideal.span {generator g T} := by
  refine induction_by_bumps (fun B => (integralCycleIdeal E B).ideal U =
    Ideal.span {generator g B}) ?_ ?_ T ht
  · simp [generator,equationProduct]
  · intro B i hb ih
    have e : (E i).ideal U = Ideal.span {(g i).x} := by
      ext z
      exact ((g i).ideal z).trans Ideal.mem_span_singleton.symm
    have hi : integralCycleIdeal E (bump B i) = E i * integralCycleIdeal E B :=
      integralCycleIdeal_bump E B hb i
    unfold generator at ih ⊢
    rw [hi,AffineRingData.product_step _ _ _ hb,← Ideal.span_singleton_mul_span_singleton]
    exact congrArg₂ (· * ·) e ih

theorem generator_ne [IsProper f] [IsIntegral X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V} (snc : D.transverse) [Nonempty U.val]
    (l : V.over ≤ U.val) (g : ∀ i, ComponentEquation E i U) (T : ICycle ι) :
    generator g T ≠ 0 := by
  letI := fieldAlgebra ρ f
  unfold generator equationProduct
  refine Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ ?_
  intro e
  change (g i).x = 0 at e
  obtain ⟨_,_,b,_,_,eb⟩ := equation_ratios D (fieldAlgebra_coefficients ρ f) l g i i
  apply parameter_ne D snc i
  rw [eb,e,map_zero,mul_zero]

theorem image_iff [F.IsQuasicoherent] (I : X.IdealSheafData) (U : X.affineOpens)
    (x : Γ(X,U.val)) (hx : I.ideal U = Ideal.span {x}) (v : Γ(F,U.val)) :
    (∃ z, (cycleTwistι I F).app U.val z = v) ↔ ∃ w : Γ(F,U.val), x • w = v := by
  rw [affine_multiple,hx]
  constructor
  · intro h
    refine Submodule.smul_induction_on h ?_ ?_
    · intro a ha y _
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨r • y,by rw [hr,mul_smul]⟩
    · rintro a b ⟨v,hv⟩ ⟨w,hw⟩
      exact ⟨v+w,by rw [smul_add,hv,hw]⟩
  · rintro ⟨w,rfl⟩
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_refl x)) Submodule.mem_top

end QHD.StacksBridge.OpenCech.Pluri
