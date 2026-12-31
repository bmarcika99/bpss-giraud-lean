import QHD.StacksBridge.AnalyticLineCocycles

/-! # The partition of unity operator for sections with coefficients in a line

An input over A ∩ B is multiplied by a weight supported in A. The
result extends smoothly to all of B. The operation commutes with
restriction in B, even when the small open has a different presentation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff Topology

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.HodgeComparison.Dolbeault

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
    {M : _root_.Modules (holoSpace V)} {A B D : Opens V}

open scoped Stacks.StandardDerivedModel

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

namespace LineCover

variable (C : LineCover M) [IsManifold 𝓘(ℂ,CPlane) ∞ V]
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
  [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
  {R : SmoothLaw E} {S : SmoothLaw F}
  {ι : Type} [Fintype ι] {U : ι → Opens V}

open Filter IsManifold
attribute [local instance] real_surface

abbrev sectionModule (C : LineCover M) (R : SmoothLaw E) (B : Opens V) : ModuleCat.{0} ℂ :=
  (ModuleCat.restrictScalars (algebraMap ℂ (↥(holoRing B)))).obj
    (ModuleCat.of (↥(holoRing B)) (C.sections R B))

def restrict (R : SmoothLaw E) (k : A ≤ B) :
    C.sectionModule R B →ₗ[ℂ] C.sectionModule R A where
  toFun := C.restrictLine R k
  map_add' := (C.restrictLine R k).map_add
  map_smul' c a := (C.restrictLine R k).map_smulₛₗ (algebraMap ℂ (↥(holoRing B)) c) a

def derivative {d : SmoothOperator R S} (h : Compatible d) (B : Opens V) :
    C.sectionModule R B →ₗ[ℂ] C.sectionModule S B where
  toFun := C.diff h B
  map_add' := (C.diff h B).map_add
  map_smul' c a := (C.diff h B).map_smul (algebraMap ℂ (↥(holoRing B)) c) a

theorem derivative_res {d : SmoothOperator R S} (h : Compatible d)
    (k : A ≤ B) (a : C.sectionModule R B) :
    C.derivative h A (C.restrict R k a) = C.restrict S k (C.derivative h B a) :=
  C.diff_res h k a

theorem restrict_restrict (k : A ≤ B) (l : B ≤ D) (a : C.sectionModule R D) :
    C.restrict R k (C.restrict R l a) = C.restrict R (k.trans l) a := rfl

theorem derivative_sq (a : C.sectionModule zeroLaw B) :
    C.derivative last_compatible B (C.derivative first_compatible B a) = 0 :=
  congrArg (fun t : C.smooth zeroLaw ⟶ C.smooth twoLaw => secMap t B a) C.square_zero

structure Weights (U : ι → Opens V) where
  w : ι → V → ℝ
  regular : ∀ i, ContMDiff 𝓘(ℝ,CPlane) 𝓘(ℝ,ℝ) ∞ (w i)
  small : ∀ i, tsupport (w i) ⊆ (U i : Set V)
  total : ∀ x : V, ∑ i, w i x = 1

theorem weights_nonempty [CompactSpace V] [T2Space V] (cov : ∀ x : V, ∃ i, x ∈ U i) :
    Nonempty (Weights U) := by
  classical
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,CPlane) isClosed_univ
    (fun i => (U i : Set V)) (fun i => (U i).isOpen)
    (fun x _ => Set.mem_iUnion.mpr (cov x))
  exact ⟨⟨fun i x => p i x,fun i => (p i).contMDiff,hp,
    fun x => p.sum_finsupport' x (Set.mem_univ x) (Finset.subset_univ _)⟩⟩

def cutValue (A B : Opens V) (f : V → ℝ) (a : ↥(A ⊓ B) → E) (y : B) : E := by
  classical
  exact if h : y.val ∈ A then (f y.val : ℂ) • a ⟨y.val,h,y.property⟩ else 0

theorem cut_mem (a : C.sections R (A ⊓ B)) (f : V → ℝ)
    (hf : ContMDiff 𝓘(ℝ,CPlane) 𝓘(ℝ,ℝ) ∞ f) (hs : tsupport f ⊆ (A : Set V)) :
    cutValue A B f a.val ∈ C.sections R B := by
  classical
  intro l i x hxl hi
  by_cases hx : x ∈ A
  · have hy : x ∈ (A ⊓ B) ⊓ C.dom l := ⟨⟨hx,hxl.1⟩,hxl.2⟩
    apply ((cutoff_in_chart hf hi).smul ((C.readLine l a).property i x hy hi)).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi hy] with z hz
    let y := (surfaceChart i).symm z
    have hu : y ∈ (A ⊓ B) ⊓ C.dom l := hz.2
    have hw : y ∈ B ⊓ C.dom l := ⟨hu.1.2,hu.2⟩
    have hchart : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
    have ey : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
    have et : readSmooth R (C.localValue l (cutValue A B f a.val)) i z =
        R.pull (chartJac i y y) (C.localValue l (cutValue A B f a.val) ⟨y,hw⟩) :=
      (congrArg (readSmooth R (C.localValue l (cutValue A B f a.val)) i) ey.symm).trans
        (readSmooth_at R (C.localValue l (cutValue A B f a.val)) hchart hw)
    have ea : readSmooth R (C.readLine l a).val i z =
        R.pull (chartJac i y y) ((C.readLine l a).val ⟨y,hu⟩) :=
      (congrArg (readSmooth R (C.readLine l a).val i) ey.symm).trans
        (readSmooth_at R (C.readLine l a).val hchart hu)
    have ht : cutValue A B f a.val ⟨y,hw.1⟩ =
        (f y : ℂ) • a.val ⟨y,hu.1.1,hu.1.2⟩ := by
      change (if h : y ∈ A then (f y : ℂ) • a.val ⟨y,h,hw.1⟩ else 0) =
        (f y : ℂ) • a.val ⟨y,hu.1.1,hu.1.2⟩
      by_cases hA : y ∈ A
      · have harg : (⟨y,hA,hw.1⟩ : ↥(A ⊓ B)) =
            ⟨y,hu.1.1,hu.1.2⟩ := by
          apply Subtype.ext
          rfl
        simp [hA, harg]
      · exact (hA hu.1.1).elim
    let c : ℂ := (C.changeOfFrame l y).val ⟨y,C.mem y,hu.2⟩
    change readSmooth R (C.localValue l (cutValue A B f a.val)) i z =
      (f y : ℂ) • readSmooth R (C.readLine l a).val i z
    rw [et,ea]
    change R.pull (chartJac i y y) (c • cutValue A B f a.val ⟨y,hw.1⟩) =
      (f y : ℂ) • R.pull (chartJac i y y) (c • a.val ⟨y,hu.1.1,hu.1.2⟩)
    rw [ht]
    exact (congrArg (fun v : E => R.pull (chartJac i y y) v)
      (smul_comm c (f y : ℂ) (a.val ⟨y,hu.1.1,hu.1.2⟩))).trans
        ((R.pull (chartJac i y y)).map_smul (f y : ℂ)
          (c • a.val ⟨y,hu.1.1,hu.1.2⟩))
  · let W : Opens V := ⟨(tsupport f)ᶜ,isClosed_closure.isOpen_compl⟩
    have hxW : x ∈ W := fun h => hx (hs h)
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi
      (show x ∈ W ⊓ (B ⊓ C.dom l) from ⟨hxW,hxl⟩)] with z hz
    let y := (surfaceChart i).symm z
    have he : f y = 0 := image_eq_zero_of_notMem_tsupport hz.2.1
    have hy : y ∈ B ⊓ C.dom l := hz.2.2
    have ht : cutValue A B f a.val ⟨y,hy.1⟩ = 0 := by
      by_cases h : y ∈ A
      · simp only [cutValue,dif_pos h,he,Complex.ofReal_zero,zero_smul]
      · exact dif_neg h
    have hchart : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
    have ey : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
    have hlocal : C.localValue l (cutValue A B f a.val) ⟨y,hy⟩ = 0 := by
      change (C.changeOfFrame l y).val ⟨y,C.mem y,hy.2⟩ •
        cutValue A B f a.val ⟨y,hy.1⟩ = 0
      rw [ht,smul_zero]
    calc
      readSmooth R (C.localValue l (cutValue A B f a.val)) i z =
          readSmooth R (C.localValue l (cutValue A B f a.val)) i (surfaceChart i y) :=
        congrArg (readSmooth R (C.localValue l (cutValue A B f a.val)) i) ey.symm
      _ = R.pull (chartJac i y y) (C.localValue l (cutValue A B f a.val) ⟨y,hy⟩) :=
        readSmooth_at R (C.localValue l (cutValue A B f a.val)) hchart hy
      _ = 0 := by rw [hlocal,map_zero]

variable (p : Weights U)

def cut (R : SmoothLaw E) (i : ι) (B : Opens V) :
    C.sectionModule R (U i ⊓ B) →ₗ[ℂ] C.sectionModule R B := by
  classical
  let t (a : C.sections R (U i ⊓ B)) : C.sections R B :=
    ⟨cutValue (U i) B (p.w i) a.val,C.cut_mem a (p.w i) (p.regular i) (p.small i)⟩
  refine { toFun := t, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    change t (a+b) = t a + t b
    apply Subtype.ext
    funext y
    let u : C.sections R (U i ⊓ B) := a
    let v : C.sections R (U i ⊓ B) := b
    change cutValue (U i) B (p.w i) (u.val + v.val) y =
      cutValue (U i) B (p.w i) u.val y + cutValue (U i) B (p.w i) v.val y
    by_cases h : y.val ∈ U i
    · simp only [cutValue,dif_pos h,Pi.add_apply,smul_add]
    · simp only [cutValue,dif_neg h,add_zero]
  · intro c a
    change t ((algebraMap ℂ (↥(holoRing (U i ⊓ B))) c) • (show C.sections R (U i ⊓ B) from a)) =
      (algebraMap ℂ (↥(holoRing B)) c) • t a
    apply Subtype.ext
    funext y
    let b : C.sections R (U i ⊓ B) := a
    change cutValue (U i) B (p.w i) (c • b.val) y =
      c • cutValue (U i) B (p.w i) b.val y
    by_cases h : y.val ∈ U i
    · simp only [cutValue,dif_pos h,Pi.smul_apply]
      exact smul_comm (p.w i y.val : ℂ) c (b.val ⟨y.val,h,y.property⟩)
    · simp only [cutValue,dif_neg h,smul_zero]

def mix (R : SmoothLaw E) (B : Opens V) :
    (∀ i, C.sectionModule R (U i ⊓ B)) →ₗ[ℂ] C.sectionModule R B :=
  ∑ i, (C.cut p R i B).comp (LinearMap.proj i)

theorem mix_apply (a : ∀ i, C.sectionModule R (U i ⊓ B)) :
    C.mix p R B a = ∑ i, C.cut p R i B (a i) := by
  simp only [mix,LinearMap.sum_apply,LinearMap.comp_apply,LinearMap.proj_apply]

theorem mix_res (k : A ≤ B) (a : ∀ i, C.sectionModule R (U i ⊓ B)) :
    C.restrict R k (C.mix p R B a) =
      C.mix p R A (fun i => C.restrict R (inf_le_inf (le_refl (U i)) k) (a i)) := by
  classical
  rw [C.mix_apply,C.mix_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change C.restrictLine R k (C.cut p R i B (a i)) =
    (show C.sections R A from C.cut p R i A
      (C.restrict R (inf_le_inf (le_refl (U i)) k) (a i)))
  apply Subtype.ext
  funext y
  let b : C.sections R (U i ⊓ B) := a i
  change cutValue (U i) B (p.w i) b.val ⟨y.val,k y.property⟩ =
    cutValue (U i) A (p.w i) (fun z => b.val ⟨z.val,z.property.1,k z.property.2⟩) y
  by_cases h : y.val ∈ U i
  · simp only [cutValue,dif_pos h]
  · simp only [cutValue,dif_neg h]

theorem mix_res_self (a : C.sectionModule R B) :
    C.mix p R B (fun i => C.restrict R (inf_le_right : U i ⊓ B ≤ B) a) = a := by
  classical
  rw [C.mix_apply]
  let b : C.sections R B := a
  let ev (y : B) : C.sectionModule R B →ₗ[ℂ] E :=
    { toFun := fun s => (show C.sections R B from s).val y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices ∀ y : B, ev y (∑ i, C.cut p R i B
      (C.restrict R (inf_le_right : U i ⊓ B ≤ B) a)) = ev y a by
    exact Subtype.ext (funext this)
  intro y
  rw [map_sum]
  have h (i : ι) : ev y (C.cut p R i B
      (C.restrict R (inf_le_right : U i ⊓ B ≤ B) a)) = (p.w i y.val : ℂ) • b.val y := by
    change cutValue (U i) B (p.w i) (fun z => b.val ⟨z.val,z.property.2⟩) y = _
    by_cases h : y.val ∈ U i
    · exact dif_pos h
    · have he : p.w i y.val = 0 := image_eq_zero_of_notMem_tsupport (fun hm => h (p.small i hm))
      simp only [cutValue,dif_neg h,he,Complex.ofReal_zero,zero_smul]
  simp only [h,← Finset.sum_smul,← Complex.ofReal_sum,p.total,Complex.ofReal_one,one_smul] <;> rfl

end LineCover

end QHD.StacksBridge.Analytification
