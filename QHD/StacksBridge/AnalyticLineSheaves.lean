import QHD.StacksBridge.AnalyticLineDifferential
import QHD.StacksBridge.DolbeaultSoft

/-! # The line-valued smooth sheaves and their soft extensions -/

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

namespace LineCover

variable (C : LineCover M) {i j : V}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
  {R : SmoothLaw E} {S : SmoothLaw F}

open Filter IsManifold

theorem glue {ι : Type} (U : ι → Opens V) (a : ∀ i, C.sections R (U i))
    (ha : ∀ i j, C.restrictLine R (inf_le_left : U i ⊓ U j ≤ U i) (a i) =
      C.restrictLine R (inf_le_right : U i ⊓ U j ≤ U j) (a j)) :
    ∃! b : C.sections R (iSup U), ∀ i, C.restrictLine R (le_iSup U i) b = a i := by
  classical
  have cov (x : ↥(iSup U)) : ∃ i, x.val ∈ U i := Opens.mem_iSup.mp x.property
  choose j hj using cov
  let f : ↥(iSup U) → E := fun x => (a (j x)).val ⟨x.val,hj x⟩
  have hf (x : ↥(iSup U)) (i : ι) (h : x.val ∈ U i) :
      f x = (a i).val ⟨x.val,h⟩ :=
    congrArg (fun t : C.sections R (U (j x) ⊓ U i) =>
      t.val ⟨x.val,hj x,h⟩) (ha (j x) i)
  have smooth : f ∈ C.sections R (iSup U) := by
    intro l k x hx hk
    let y : ↥(iSup U) := ⟨x,hx.1⟩
    have le := inf_le_inf (le_iSup U (j y)) (le_refl (C.dom l))
    have h : x ∈ U (j y) ⊓ C.dom l := ⟨hj y,hx.2⟩
    have e := readSmooth_congr R (C.localValue l (a (j y)).val) (C.localValue l f) le
      (fun z hz => congrArg (fun v : E =>
        (C.changeOfFrame l z).val ⟨z,C.mem z,hz.2⟩ • v)
        (hf ⟨z,le_iSup U (j y) hz.1⟩ (j y) hz.1).symm) hk h
    exact ((C.readLine l (a (j y))).property k x h hk).congr_of_eventuallyEq e.symm
  refine ⟨⟨f,smooth⟩,?_,?_⟩
  · intro i
    exact Subtype.ext (funext fun x => hf ⟨x.val,le_iSup U i x.property⟩ i x.property)
  · intro b hb
    exact Subtype.ext (funext fun x => congrArg
      (fun t : C.sections R (U (j x)) => t.val ⟨x.val,hj x⟩) (hb (j x)))

def presheaf (R : SmoothLaw E) : TopCat.Presheaf AddCommGrpCat.{0} V where
  obj U := AddCommGrpCat.of (C.sections R U.unop)
  map i := AddCommGrpCat.ofHom (C.restrictLine R i.unop.le).toAddMonoidHom
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  map_comp _ _ := by
    apply ConcreteCategory.hom_ext
    intro a
    rfl

def smooth (R : SmoothLaw E) : _root_.Modules (holoSpace V) := by
  letI : ∀ U, Module ((Stacks.SheafOfModules.Tensor.ringSheaf (holoStructure V)).obj.obj U)
      ((C.presheaf R).obj U) :=
    fun U => inferInstanceAs (Module (↥(holoRing U.unop)) (C.sections R U.unop))
  refine ⟨PresheafOfModules.ofPresheaf
    (R := (Stacks.SheafOfModules.Tensor.ringSheaf (holoStructure V)).obj)
    (C.presheaf R) (fun {_ _} _ _ _ => rfl),?_⟩
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing (C.presheaf R)).mpr
  intro ι U a ha
  exact C.glue U (R := R) a ha

variable [IsManifold 𝓘(ℂ,CPlane) ∞ V]

def differential {d : SmoothOperator R S} (h : Compatible d) : C.smooth R ⟶ C.smooth S where
  val :=
    { app U := (ModuleCat.homEquiv (M := (C.smooth R).val.obj U)
        (N := (C.smooth S).val.obj U)).symm (C.diff h U.unop)
      naturality := by
        intro U W l
        apply ModuleCat.hom_ext
        exact LinearMap.ext (C.diff_res h l.unop.le) }

theorem extend (a : C.sections R B) (f : V → ℝ)
    (hf : ContMDiff 𝓘(ℝ,CPlane) 𝓘(ℝ,ℝ) ∞ f)
    (h₀ : ∀ᶠ x in 𝓝ˢ (B : Set V)ᶜ, f x = 0)
    [IsManifold 𝓘(ℝ,CPlane) ∞ V] :
    ∃ b : C.sections R ⊤, ∀ (x : V) (hx : x ∈ B),
      b.val ⟨x,trivial⟩ = (f x : ℂ) • a.val ⟨x,hx⟩ := by
  classical
  let t : ↥(⊤ : Opens V) → E := fun y =>
    if h : y.val ∈ B then (f y.val : ℂ) • a.val ⟨y.val,h⟩ else 0
  refine ⟨⟨t,?_⟩,fun x hx => dif_pos hx⟩
  intro l i x hxl hi
  by_cases hx : x ∈ B
  · have hy : x ∈ B ⊓ C.dom l := ⟨hx,hxl.2⟩
    apply ((cutoff_in_chart hf hi).smul ((C.readLine l a).property i x hy hi)).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi hy] with z hz
    let y := (surfaceChart i).symm z
    have hu : y ∈ B ⊓ C.dom l := hz.2
    have hw : y ∈ (⊤ : Opens V) ⊓ C.dom l := ⟨trivial,hu.2⟩
    change readSmooth R (C.localValue l t) i z = (f y : ℂ) •
      readSmooth R (C.localValue l a.val) i z
    have hs : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
    have ey : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
    have et : readSmooth R (C.localValue l t) i z =
        R.pull (chartJac i y y) (C.localValue l t ⟨y,hw⟩) :=
      (congrArg (readSmooth R (C.localValue l t) i) ey.symm).trans
        (readSmooth_at R (C.localValue l t) hs hw)
    have ea : readSmooth R (C.localValue l a.val) i z =
        R.pull (chartJac i y y) (C.localValue l a.val ⟨y,hu⟩) :=
      (congrArg (readSmooth R (C.localValue l a.val) i) ey.symm).trans
        (readSmooth_at R (C.localValue l a.val) hs hu)
    have ht : t ⟨y,trivial⟩ = (f y : ℂ) • a.val ⟨y,hu.1⟩ := dif_pos hu.1
    let c : ℂ := (C.changeOfFrame l y).val ⟨y,C.mem y,hu.2⟩
    rw [et,ea]
    change R.pull (chartJac i y y) (c • t ⟨y,trivial⟩) =
      (f y : ℂ) • R.pull (chartJac i y y) (c • a.val ⟨y,hu.1⟩)
    rw [ht]
    exact (congrArg (fun v : E => R.pull (chartJac i y y) v)
      (smul_comm c (f y : ℂ) (a.val ⟨y,hu.1⟩))).trans
        ((R.pull (chartJac i y y)).map_smul (f y : ℂ) (c • a.val ⟨y,hu.1⟩))
  · obtain ⟨W,hW,hsub,hw⟩ := mem_nhdsSet_iff_exists.mp
      (show {y | f y = 0} ∈ 𝓝ˢ (B : Set V)ᶜ from h₀)
    let D : Opens V := ⟨W,hW⟩
    apply (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
    filter_upwards [chartDomain_near hi
      (show x ∈ D ⊓ C.dom l from ⟨hsub hx,hxl.2⟩)] with z hz
    let y := (surfaceChart i).symm z
    have he : f y = 0 := hw hz.2.1
    have hy : y ∈ (⊤ : Opens V) ⊓ C.dom l := ⟨trivial,hz.2.2⟩
    have ht : t ⟨y,trivial⟩ = 0 := by
      by_cases h : y ∈ B
      · simp only [t,dif_pos h,he,Complex.ofReal_zero,zero_smul]
      · exact dif_neg h
    change readSmooth R (C.localValue l t) i z = 0
    have hs : y ∈ (surfaceChart i).source := (surfaceChart i).map_target hz.1
    have ey : surfaceChart i y = z := (surfaceChart i).right_inv hz.1
    have hlocal : C.localValue l t ⟨y,hy⟩ = 0 := by
      change (C.changeOfFrame l y).val ⟨y,C.mem y,hy.2⟩ • t ⟨y,trivial⟩ = 0
      rw [ht,smul_zero]
    calc
      readSmooth R (C.localValue l t) i z =
          readSmooth R (C.localValue l t) i (surfaceChart i y) :=
        congrArg (readSmooth R (C.localValue l t) i) ey.symm
      _ = R.pull (chartJac i y y) (C.localValue l t ⟨y,hy⟩) :=
        readSmooth_at R (C.localValue l t) hs hy
      _ = 0 := by rw [hlocal,map_zero]

theorem soft [CompactSpace V] [T2Space V] (R : SmoothLaw E) :
    Stacks.Topology.IsSoft ((_root_.SheafOfModules.toSheaf _).obj (C.smooth R)) := by
  letI : IsManifold 𝓘(ℝ,CPlane) ∞ V := real_surface
  intro K hK U hKU a
  have hd : Disjoint (U : Set V)ᶜ K := Set.disjoint_left.mpr fun _ hx hk => hx (hKU hk)
  obtain ⟨f,h₀,h₁,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,CPlane)
    U.isOpen.isClosed_compl hK hd (n := ⊤)
  obtain ⟨b,hb⟩ := C.extend (B := U) (R := R) a f f.contMDiff h₀
  obtain ⟨W,hW,hsub,hw⟩ := mem_nhdsSet_iff_exists.mp
    (show {y | f y = 1} ∈ 𝓝ˢ K from h₁)
  let D : Opens V := U ⊓ ⟨W,hW⟩
  have k : D ≤ U := inf_le_left
  refine ⟨b,D,k,fun _ hx => ⟨hKU hx,hsub hx⟩,?_⟩
  change C.restrictLine R (show D ≤ ⊤ from le_top) b =
    C.restrictLine R k (show C.sections R U from a)
  apply Subtype.ext
  funext y
  have he : f y.val = 1 := hw y.property.2
  exact (hb y.val (k y.property)).trans (by rw [he,Complex.ofReal_one,one_smul] <;> rfl)

end LineCover

end QHD.StacksBridge.Analytification
