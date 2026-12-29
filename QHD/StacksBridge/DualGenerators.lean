import QHD.StacksBridge.LineShift

/-! # Dual generators of opposite twists

A generator of the conormal line determines a unique section of the
normal line whose product with it is 1. This normalization works on
any smaller open and detects the scheme-theoretic kernel.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjTrivialization
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge.EmbeddedLine

attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} (Y : EmbeddedLine ρ f)
    {U V : X.Opens} {n q : ℤ}

def evaluation (b : Γ(X,U)) (p : Y.patch U) : LocalValue p.val :=
  HomogeneousLocalization.val
    ((show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
      (op (Y.patch U)) from Y.j.app U b).val p)

theorem value_smul (b : Γ(X,U)) (z : Γ(Y.push n,U)) (p : Y.patch U) :
    Y.value n U (b • z) p = Y.evaluation b p * Y.value n U z p := rfl

theorem neutral (hu : IsAffineOpen U) (h : Y.InChart U) (n : ℤ) (hn : n = 0) :
    ∃ e : Γ(Y.push n,U), (∀ p : Y.patch U, Y.value n U e p = 1) ∧
      ∀ w : Γ(Y.push n,U), ∃ c : Γ(X,U), w = c • e := by
  subst n
  letI : IsClosedImmersion Y.j := Y.closed
  obtain ⟨g,hg⟩ := h
  let a : Γ(pLine K,Y.patch U) ≃ₗ[Γ(pLine K,Y.patch U)] Γ(pLineTwist K 0,Y.patch U) :=
    trivializingEquiv (polyGrading K 1) g.property 0 hg
  refine ⟨a 1,?_,?_⟩
  · intro p
    have e : Y.value 0 U (a 1) p = trivializingFun (polyGrading K 1) 0 hg p := by
      exact (congrArg (fun s : LocalValue p.val =>
        s * trivializingFun (polyGrading K 1) 0 hg p)
        (HomogeneousLocalization.val_one (𝒜 := polyGrading K 1)
          (x := p.val.asHomogeneousIdeal.toIdeal.primeCompl))).trans (one_mul _)
    rw [e,trivializingFun,← Localization.mk_one] <;>
      exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))
  · intro w
    obtain ⟨r,hr⟩ := a.surjective w
    obtain ⟨c,hc⟩ := Y.j.app_surjective U hu r
    refine ⟨c,?_⟩
    change (w : Γ(pLineTwist K 0,Y.patch U)) = Y.j.app U c • a 1
    rw [hc,← map_smul,smul_eq_mul,mul_one,hr]

def Dual (g : Γ(Y.push q,U)) (z : Γ(Y.push n,U)) : Prop :=
  ∀ p : Y.patch U, Y.value q U g p * Y.value n U z p = 1

theorem dual_exists (hu : IsAffineOpen U) (h : Y.InChart U) (n : ℤ)
    (g : Γ(Y.push (-n),U)) (hg : ∀ s : Γ(Y.push (-n),U), ∃ a : Γ(X,U), s = a • g) :
    ∃ z : Γ(Y.push n,U), Y.Dual g z ∧ ∀ s : Γ(Y.push n,U), ∃ a : Γ(X,U), s = a • z := by
  obtain ⟨w⟩ := Y.shift_exists hu h (-n) n
  obtain ⟨e,he,ec⟩ := Y.neutral hu h (-n+n) (neg_add_cancel n)
  obtain ⟨b,hb⟩ := hg w.gen
  obtain ⟨c,hc⟩ := w.cyclic g
  let z := w.equiv.symm (b • e)
  have hz : w.equiv z = b • e := w.equiv.apply_symm_apply _
  have product (s : Γ(Y.push n,U)) (a : Γ(X,U)) (ha : w.equiv s = a • e) (p : Y.patch U) :
      Y.value (-n) U w.gen p * Y.value n U s p = Y.evaluation a p := by
    rw [← w.product,ha,Y.value_smul,he,mul_one]
  have dual : Y.Dual g z := by
    intro p
    apply (w.unit p).mul_right_inj.mp
    rw [mul_one,mul_left_comm,product z b hz]
    exact (mul_comm _ _).trans ((Y.value_smul b g p).symm.trans
      (congrArg (fun t => Y.value (-n) U t p) hb.symm))
  refine ⟨z,dual,?_⟩
  intro s
  obtain ⟨a,ha⟩ := ec (w.equiv s)
  refine ⟨c * a,Y.value_ext fun p => ?_⟩
  have eg : Y.value (-n) U g p = Y.evaluation c p * Y.value (-n) U w.gen p :=
    (congrArg (fun t => Y.value (-n) U t p) hc).trans (Y.value_smul c w.gen p)
  have es : Y.value (-n) U g p * Y.value n U s p =
      Y.evaluation c p * Y.evaluation a p := by
    rw [eg,mul_assoc,product s a ha]
  rw [mul_smul,Y.value_smul,Y.value_smul,← mul_assoc,← es,mul_right_comm,dual p,one_mul]

variable {Y} {g : Γ(Y.push q,U)} {z z' : Γ(Y.push n,U)}

theorem Dual.unique (d : Y.Dual g z) (d' : Y.Dual g z') : z = z' := by
  apply Y.value_ext
  intro p
  exact (IsUnit.of_mul_eq_one _ (d p)).mul_right_inj.mp ((d p).trans (d' p).symm)

theorem Dual.restrict (d : Y.Dual g z) (h : V ≤ U) :
    Y.Dual (OpenCech.res (Y.push q) h g) (OpenCech.res (Y.push n) h z) :=
  fun p => d ⟨p.val,h p.property⟩

theorem Dual.change {r : Γ(X,U)} (d : Y.Dual (r • g) z) : Y.Dual g (r • z) := by
  intro p
  have e := d p
  rw [Y.value_smul,mul_assoc] at e
  rw [Y.value_smul,mul_left_comm]
  exact e

theorem Dual.annihilator (d : Y.Dual g z) (b : Γ(X,U)) :
    b • z = 0 ↔ Y.j.app U b = 0 := by
  constructor
  · intro h
    refine Subtype.ext (funext fun p => HomogeneousLocalization.val_injective _ ?_)
    have hz : Y.value n U (b • z) p = 0 := by rw [h] <;> rfl
    rw [Y.value_smul] at hz
    have hu : IsUnit (Y.value n U z p) :=
      IsUnit.of_mul_eq_one_right _ (d p)
    have hb : Y.evaluation b p = 0 := hu.mul_left_inj.mp (hz.trans (zero_mul _).symm)
    exact hb.trans (HomogeneousLocalization.val_zero (𝒜 := polyGrading K 1)
      (x := p.val.asHomogeneousIdeal.toIdeal.primeCompl)).symm
  · intro h
    apply Y.value_ext
    intro p
    have hb : Y.evaluation b p = 0 :=
      (congrArg (fun t : Γ(pLine K,Y.patch U) =>
        HomogeneousLocalization.val
          ((show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
            (op (Y.patch U)) from t).val p)) h).trans
        (HomogeneousLocalization.val_zero (𝒜 := polyGrading K 1)
          (x := p.val.asHomogeneousIdeal.toIdeal.primeCompl))
    calc
      Y.value n U (b • z) p = Y.evaluation b p * Y.value n U z p :=
        Y.value_smul b z p
      _ = 0 := (congrArg (fun t : LocalValue p.val => t * Y.value n U z p) hb).trans
        (zero_mul _)
      _ = Y.value n U 0 p := rfl

end QHD.StacksBridge.EmbeddedLine

#print axioms QHD.StacksBridge.EmbeddedLine.dual_exists
#print axioms QHD.StacksBridge.EmbeddedLine.Dual.annihilator
