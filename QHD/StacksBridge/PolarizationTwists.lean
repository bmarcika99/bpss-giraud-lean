import QHD.StacksBridge.RationalPolarization

/-! # The change of frame for a word of hyperplane sections -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.Cohomology.FormalFunctions (baseRingHom)
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

attribute [local implicit_reducible] Stacks.SheafOfModules.Tensor.ringSheaf

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {L : X.Modules} [IsInvertibleModule X L] {ι : Type*} {s : ι → Γ(L, ⊤)}
  {U V W : X.Opens}

def overK (p : X ⟶ Spec (.of K)) {F G : X.Modules}
    (e : Γ(F,U) ≃ₗ[Γ(X,U)] Γ(G,U)) : localH p F U ≃ₗ[K] localH p G U where
  toFun := e
  invFun := e.symm
  left_inv := e.symm_apply_apply
  right_inv := e.apply_symm_apply
  map_add' := e.map_add
  map_smul' k x := e.map_smul (scalars X U (baseRingHom K p k)) x

def putSection (F : X.Modules) (s : Γ(L, ⊤)) (h : W ≤ nvOpen L s) :
    Γ(F,W) ≃ₗ[Γ(X,W)] Γ(tensor F L,W) :=
  Stacks.TensorPowerTrivialize.schemeTensorSectionsEquiv F L s h

theorem put_res (F : X.Modules) (t : Γ(L, ⊤)) (h : V ≤ nvOpen L t)
    (k : W ≤ V) (r : Γ(F,V)) :
    res (tensor F L) k (putSection F t h r) = putSection F t (k.trans h) (res F k r) :=
  Stacks.TensorPowerTrivialize.map_schemeTensorSectionsEquiv F L t h (k.trans h)
    (homOfLE k) r

theorem put_ratio (F : X.Modules) (s : ι → Γ(L, ⊤)) {i j : ι}
    (hi : W ≤ nvCover s i) (hj : W ≤ nvCover s j) (v : Γ(F,W)) :
    putSection F (s j) hj v = resO hi (ratio s i j) • putSection F (s i) hi v := by
  let t := Stacks.SheafOfModules.tensorSectionsAt X.presheaf
    (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (op W) F L v
  have e (k : ι) (h : W ≤ nvCover s k) : putSection F (s k) h v = t (resT W (s k)) :=
    Stacks.TensorPowerTrivialize.schemeTensorSectionsEquiv_apply F L (s k) h v
  refine (e j hj).trans ((congrArg t (resO_ratio_smul s hi j).symm).trans ?_)
  refine Eq.trans ?_ (congrArg (fun z : Γ(tensor F L,W) => resO hi (ratio s i j) • z) (e i hi).symm)
  exact Stacks.AlgebraicGeometry.GradedAlgebraTwist.tensorSectionsAt_smul_right
    X.presheaf (Stacks.SheafInternalHom.isSheaf_structureRingPresheaf X) (op W) F L
    (resO hi (ratio s i j)) v (resT W (s i))

variable (p : X ⟶ Spec (.of K)) {β : Type*} {M : Type u} [AddCommGroup M]
  [Module K M] [Module X.functionField M]

/-- Allow an arbitrary coefficient on the intersection. This gives
an induction on the number of linear factors without extending a
coefficient to either of the two larger opens. -/
def WeightedFrames (F : X.Modules) (D : β → X.Opens) (H : β → Submodule K M)
    (w : β → β → X.functionField) : Prop :=
  ∃ e : ∀ i, H i ≃ₗ[K] localH p F (D i),
    ∀ i j, ∀ r : H i, ∀ t : H j, ∀ W : X.Opens, ∀ hW : Nonempty W,
      ∀ hi : W ≤ D i, ∀ hj : W ≤ D j, ∀ c : Γ(X,W),
        res F hi (e i r) = c • res F hj (e j t) ↔
          r.val = (@generic X _ W hW c * w i j) • t.val

variable {p} {D : β → X.Opens} {H : β → Submodule K M} {w : β → β → X.functionField}
  {F G : X.Modules}

theorem frames_iso (f : WeightedFrames p F D H w) (g : F ≅ G) :
    WeightedFrames p G D H w := by
  obtain ⟨e, he⟩ := f
  refine ⟨fun i => (e i).trans (overK p (F := F) (G := G) (U := D i) (sectionsIso g _)), ?_⟩
  intro i j r t W hW hi hj c
  change res G hi (sectionsIso g _ (e i r)) = c • res G hj (sectionsIso g _ (e j t)) ↔ _
  rw [← sectionsIso_res, ← sectionsIso_res, ← map_smul, (sectionsIso g W).injective.eq_iff]
  exact he i j r t W hW hi hj c

theorem frames_linear {a : ι → X.functionField} (ha : RationalLabels s a)
    (f : WeightedFrames p F D H w) (j : β → ι) (hj : ∀ i, D i ≤ nvCover s (j i)) :
    WeightedFrames p (tensor F L) D H
      (fun x y => ((a (j x))⁻¹ * a (j y)) * w x y) := by
  obtain ⟨e, he⟩ := f
  refine ⟨fun i => (e i).trans (overK p (F := F) (G := tensor F L) (U := D i)
    (putSection F (s (j i)) (hj i))), ?_⟩
  intro x y r t W hW hx hy c
  letI : Nonempty (nvCover s (j x)) :=
    ⟨⟨genericPoint X, (hx.trans (hj x)) (meets_eta W)⟩⟩
  change res (tensor F L) hx (putSection F (s (j x)) (hj x) (e x r)) =
    c • res (tensor F L) hy (putSection F (s (j y)) (hj y) (e y t)) ↔ _
  rw [put_res, put_res, put_ratio F s (hx.trans (hj x)) (hy.trans (hj y)),
    ← mul_smul, ← map_smul, (putSection F _ (hx.trans (hj x))).injective.eq_iff,
    he x y r t W hW hx hy, map_mul]
  change (r.val = (generic X W c *
      generic X W (X.presheaf.map (homOfLE (hx.trans (hj x))).op (ratio s (j x) (j y))) *
      w x y) • t.val) ↔ _
  rw [generic_res, ha.2, mul_assoc]

def twistSucc (L F : X.Modules) [IsInvertibleModule X L] (n : ℕ) :
    tensor (twist L F n) L ≅ twist L F (n + 1) :=
  let T := tensorPowModule X L (n : ℤ)
  let e : tensorPowModule X L ((n + 1 : ℕ) : ℤ) ≅ tensor T L :=
    Stacks.RelativeVeryAmple.tensorPowModuleCongr X L
      (show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by rw [Nat.cast_add, Nat.cast_one]) ≪≫
      (tensorPowModuleAddIso X L (n : ℤ) 1).symm ≪≫
      Stacks.RelativeVeryAmple.tensorModulesMapIso X (Iso.refl T) (tensorPowModuleOneIso X L)
  Stacks.SheafOfModules.Invertible.tensorProductAssociator X.presheaf X.ringCatIsSheaf F T L ≪≫
    Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X) (Iso.refl F) e.symm

theorem frames_zero (L : X.Modules) [IsInvertibleModule X L] (f : WeightedFrames p F D H w) :
    WeightedFrames p (twist L F 0) D H w := by
  have e : tensorPowModule X L ((0 : ℕ) : ℤ) ≅ unit X := tensorPowModuleZeroIso X L
  exact frames_iso f ((Stacks.SheafOfModules.Invertible.tensorProductRightUnitor
    X.presheaf X.ringCatIsSheaf F).symm ≪≫
      Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (X := X) (Iso.refl F) e.symm)

theorem frames_power {a : ι → X.functionField} (ha : RationalLabels s a)
    (f : WeightedFrames p F D H (fun _ _ => 1))
    (j : β → ι) (hj : ∀ i, D i ≤ nvCover s (j i)) (d : ℕ) :
    WeightedFrames p (twist L F d) D H
      (fun x y => ((a (j x))⁻¹ * a (j y)) ^ d) := by
  induction d with
  | zero => simpa only [pow_zero] using frames_zero L f
  | succ d ih =>
    simpa only [pow_succ'] using frames_iso (frames_linear ha ih j hj) (twistSucc L F d)

theorem frames_double {a : ι → X.functionField} (ha : RationalLabels s a)
    (f : WeightedFrames p F D H (fun _ _ => 1))
    (j k : β → ι) (hj : ∀ i, D i ≤ nvCover s (j i)) (hk : ∀ i, D i ≤ nvCover s (k i)) (d : ℕ) :
    WeightedFrames p (twist L F (2 * d)) D H
      (fun x y => (((a (k x))⁻¹ * a (k y)) * ((a (j x))⁻¹ * a (j y))) ^ d) := by
  induction d with
  | zero => simpa only [pow_zero, mul_zero] using frames_zero L f
  | succ d ih =>
    have f₁ := frames_iso (frames_linear ha ih j hj) (twistSucc L F (2 * d))
    have f₂ := frames_iso (frames_linear ha f₁ k hk) (twistSucc L F (2 * d + 1))
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by omega]
    simpa only [pow_succ', mul_assoc] using f₂

theorem frames_read (hD : ∀ i, Nonempty (D i)) (f : WeightedFrames p F D H w) :
    ∃ e : ∀ i, H i ≃ₗ[K] localH p F (D i),
      ∀ i j, ∀ r : H i, ∀ t : H j,
        OpenCech.restrict (RingHom.id K) p F (inf_le_left : D i ⊓ D j ≤ D i) (e i r) =
          OpenCech.restrict (RingHom.id K) p F (inf_le_right : D i ⊓ D j ≤ D j) (e j t) ↔
          r.val = w i j • t.val := by
  obtain ⟨e, he⟩ := f
  refine ⟨e, fun i j r t => ?_⟩
  letI := hD i
  letI := hD j
  have h := he i j r t _ (meet_nonempty (D i) (D j)) inf_le_left inf_le_right 1
  rw [one_smul, map_one, one_mul] at h
  exact h

end QHD.StacksBridge.Noether
