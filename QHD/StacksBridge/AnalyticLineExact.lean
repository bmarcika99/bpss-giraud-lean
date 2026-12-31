import QHD.StacksBridge.AnalyticLineSheaves

/-! # Exactness of the line-valued Dolbeault complex on germs -/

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

abbrev zeroLaw := law0 function_regular
abbrev oneLaw := law1 function_regular
abbrev twoLaw := law2 function_regular

def value (s : analyticSections M B) (y : B) : ℂ :=
  (C.coord y.val B s).val ⟨y.val,y.property,C.mem y.val⟩

theorem localValue_coord (s : analyticSections M B) (i : V) :
    C.localValue i (C.value s) = (C.coord i B s).val :=
  funext fun y => C.switch s y.property.1 y.property.2 (C.mem y.val)

def includeSection (B : Opens V) :
    analyticSections M B →ₗ[↥(holoRing B)] C.sections zeroLaw B where
  toFun s := ⟨C.value s, by
    intro i
    rw [C.localValue_coord]
    exact (inclusion V function_regular _ (C.coord i B s)).property⟩
  map_add' s t := by
    apply Subtype.ext
    funext y
    change C.value (s+t) y = C.value s y + C.value t y
    unfold value
    rw [map_add] <;> rfl
  map_smul' c s := by
    apply Subtype.ext
    funext y
    change C.value (c • s) y = c.val y • C.value s y
    unfold value
    rw [map_smulₛₗ] <;> rfl

theorem include_read (s : analyticSections M B) (i : V) :
    C.readLine i (C.includeSection B s) =
      inclusion V function_regular _ (C.coord i B s) :=
  Subtype.ext (C.localValue_coord s i)

theorem include_onFrame (k : B ≤ C.dom i) (s : analyticSections M B) :
    C.onFrame k (C.includeSection B s) =
      inclusion V function_regular B ((C.basisEquiv k).symm s) := by
  let l : B ≤ B ⊓ C.dom i := le_inf le_rfl k
  have e : restrictHolo l (C.coord i B s) = (C.basisEquiv k).symm s := by
    apply (C.basisEquiv k).injective
    rw [LinearEquiv.apply_symm_apply]
    have h := congrArg (secRes M l) (C.decompose i s)
    rw [map_smulₛₗ,secRes_comp,secRes_comp,secRes_self] at h
    exact h
  unfold onFrame
  rw [C.include_read,← e] <;> rfl

def aug : M ⟶ C.smooth zeroLaw where
  val :=
    { app B := (ModuleCat.homEquiv (M := M.val.obj B)
        (N := (C.smooth zeroLaw).val.obj B)).symm (C.includeSection B.unop)
      naturality := by
        intro U W l
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        change C.includeSection W.unop (secRes M l.unop.le s) =
          C.restrictLine zeroLaw l.unop.le (C.includeSection U.unop s)
        apply Subtype.ext
        funext y
        change C.value (secRes M l.unop.le s) y =
          C.value s ⟨y.val,l.unop.le y.property⟩
        unfold value
        rw [C.coord_res] <;> rfl }

theorem aug_mono : CategoryTheory.Mono C.aug := by
  apply mono_of_secMap
  apply secMap_injective_of_local
  intro i B hi
  let A := B ⊓ C.dom i
  have k : A ≤ C.dom i := inf_le_right
  refine ⟨A,inf_le_left,⟨hi,C.mem i⟩,?_⟩
  intro s t e
  have h := congrArg (C.onFrame (R := zeroLaw) k)
    (show C.includeSection A s = C.includeSection A t from e)
  rw [C.include_onFrame,C.include_onFrame] at h
  exact (C.basisEquiv k).symm.injective
    (Subtype.ext (congrArg (fun a : smoothModule zeroLaw A => a.val) h))

variable [IsManifold 𝓘(ℂ,CPlane) ∞ V]

abbrev d₀ : C.smooth zeroLaw ⟶ C.smooth oneLaw := C.differential first_compatible
abbrev d₁ : C.smooth oneLaw ⟶ C.smooth twoLaw := C.differential last_compatible

open Filter IsManifold

/-- The two scalar Dolbeault identities at the level of sections, before
constructing any sheaf morphisms. -/
private theorem scalar_augment_zero (U : Opens V) (a : formModule functionLaw U) :
    smoothDifferential (firstOp function_regular) U (inclusion V function_regular U a) = 0 := by
  apply Subtype.ext
  funext x
  have ha := a.property x.val x.val x.property (mem_chart_source CPlane x.val)
  exact Prod.ext (bar_holomorphic axisX ha) (bar_holomorphic axisY ha)

private theorem scalar_square_zero (U : Opens V) (s : smoothModule zeroLaw U) :
    smoothDifferential (lastOp function_regular) U
      (smoothDifferential (firstOp function_regular) U s) = 0 := by
  apply Subtype.ext
  funext x
  let i := x.val
  have hi := mem_chart_source CPlane i
  have e : readSmooth oneLaw (smoothDifferential (firstOp function_regular) U s).val i
      =ᶠ[𝓝 (surfaceChart i i)] grad (readSmooth zeroLaw s.val i) := by
    filter_upwards [chartDomain_near hi (show i ∈ U from x.property)] with z hz
    have h := smoothDifferential_read (firstOp function_regular) s (i := i)
      (x := (surfaceChart i).symm z) ((surfaceChart i).map_target hz.1) hz.2
    rw [(surfaceChart i).right_inv hz.1] at h
    exact h
  exact ((lastOp function_regular).germ e).trans (curl_grad (s.property i i x.property hi))

private theorem includeSection_diff_zero (B : Opens V) (s : analyticSections M B) :
    C.diff first_compatible B (C.includeSection B s) = 0 := by
  apply Subtype.ext
  funext y
  let W : Opens V := B ⊓ C.dom y.val
  let z : W := ⟨y.val,y.property,C.mem y.val⟩
  have h : C.readLine y.val (C.includeSection B s) =
      inclusion V function_regular W (C.coord y.val B s) := C.include_read s y.val
  have e : smoothDifferential (firstOp function_regular) W
      (C.readLine y.val (C.includeSection B s)) = 0 :=
    (congrArg (fun t : smoothModule zeroLaw W =>
      smoothDifferential (firstOp function_regular) W t) h).trans
        (scalar_augment_zero W (C.coord y.val B s))
  change (smoothDifferential (firstOp function_regular) W
    (C.readLine y.val (C.includeSection B s))).val z = (0 : ℂ × ℂ)
  exact congrArg (fun t : smoothModule oneLaw W => t.val z) e

private theorem diff_diff_zero (B : Opens V) (a : C.sections zeroLaw B) :
    C.diff last_compatible B (C.diff first_compatible B a) = 0 := by
  apply Subtype.ext
  funext y
  let W : Opens V := B ⊓ C.dom y.val
  let z : W := ⟨y.val,y.property,C.mem y.val⟩
  have h : C.readLine y.val (C.diff first_compatible B a) =
      smoothDifferential (firstOp function_regular) W (C.readLine y.val a) :=
    C.read_diff first_compatible a y.val
  have e : smoothDifferential (lastOp function_regular) W
      (C.readLine y.val (C.diff first_compatible B a)) = 0 :=
    (congrArg (fun t : smoothModule oneLaw W =>
      smoothDifferential (lastOp function_regular) W t) h).trans
        (scalar_square_zero W (C.readLine y.val a))
  change (smoothDifferential (lastOp function_regular) W
    (C.readLine y.val (C.diff first_compatible B a))).val z = (0 : ℂ)
  exact congrArg (fun t : smoothModule twoLaw W => t.val z) e

/-- Perform the categorical reduction with abstract modules, so that
composition and zero do not unfold the concrete smooth sheaves. -/
private theorem comp_zero_of_section_maps {P Q T : _root_.Modules (holoSpace V)}
    (g : P ⟶ Q) (h : Q ⟶ T)
    (e : ∀ (U : Opens V) (a : analyticSections P U), secMap h U (secMap g U a) = 0) :
    g ≫ h = 0 := by
  apply secMap_ext
  intro U a
  change secMap h U (secMap g U a) = 0
  exact e U a

theorem aug_zero : C.aug ≫ C.d₀ = 0 := by
  refine comp_zero_of_section_maps C.aug C.d₀ ?_
  intro B s
  change C.diff first_compatible B (C.includeSection B s) = 0
  exact C.includeSection_diff_zero B s

theorem square_zero : C.d₀ ≫ C.d₁ = 0 := by
  refine comp_zero_of_section_maps C.d₀ C.d₁ ?_
  intro B a
  change C.diff last_compatible B (C.diff first_compatible B a) = 0
  exact C.diff_diff_zero B a

theorem local_zero (a : C.sections zeroLaw B) (ha : C.diff first_compatible B a = 0)
    (x : V) (hx : x ∈ B) :
    ∃ (D : Opens V) (k : D ≤ B), x ∈ D ∧ ∃ s : analyticSections M D,
      C.includeSection D s = C.restrictLine zeroLaw k a := by
  let W := B ⊓ C.dom x
  have k : W ≤ B := inf_le_left
  have l : W ≤ C.dom x := inf_le_right
  let b := C.restrictLine zeroLaw k a
  have hb : smoothDifferential (firstOp function_regular) W (C.onFrame l b) = 0 := by
    unfold b
    rw [← C.diff_frame first_compatible,C.diff_res,ha,map_zero,C.onFrame_zero]
  let g : holoRing W := ⟨_,closed_holomorphic function_regular _ hb⟩
  refine ⟨W,k,⟨hx,C.mem x⟩,C.basisEquiv l g,C.onFrame_injective zeroLaw l ?_⟩
  rw [C.include_onFrame,LinearEquiv.symm_apply_apply] <;> rfl

theorem local_one (a : C.sections oneLaw B) (ha : C.diff last_compatible B a = 0)
    (x : V) (hx : x ∈ B) :
    ∃ (D : Opens V) (k : D ≤ B), x ∈ D ∧ ∃ b : C.sections zeroLaw D,
      C.diff first_compatible D b = C.restrictLine oneLaw k a := by
  have he : smoothDifferential (lastOp function_regular) _ (C.readLine x a) = 0 := by
    rw [← C.read_diff last_compatible,ha]
    exact Subtype.ext (funext fun _ => smul_zero _)
  obtain ⟨D,l,hD,b,hb⟩ := exact_at_one V function_regular _ (C.readLine x a) he x ⟨hx,C.mem x⟩
  have k : D ≤ B := l.trans inf_le_left
  have j : D ≤ C.dom x := l.trans inf_le_right
  refine ⟨D,k,hD,C.inFrame j (R := zeroLaw) b,C.onFrame_injective oneLaw j ?_⟩
  rw [C.diff_frame,C.on_inFrame,C.onFrame_res]
  exact hb

theorem local_two (a : C.sections twoLaw B) (x : V) (hx : x ∈ B) :
    ∃ (D : Opens V) (k : D ≤ B), x ∈ D ∧ ∃ b : C.sections oneLaw D,
      C.diff last_compatible D b = C.restrictLine twoLaw k a := by
  let t := C.readLine x a
  have hy : x ∈ B ⊓ C.dom x := ⟨hx,C.mem x⟩
  obtain ⟨f,hf,he⟩ := primitive_two (smooth_near t hy)
  obtain ⟨D,l,hD,b,hb⟩ := lift_germ (lastOp function_regular) t hy f hf he
  have k : D ≤ B := l.trans inf_le_left
  have j : D ≤ C.dom x := l.trans inf_le_right
  refine ⟨D,k,hD,C.inFrame j b,C.onFrame_injective twoLaw j ?_⟩
  rw [C.diff_frame,C.on_inFrame,C.onFrame_res]
  exact hb

end LineCover

end QHD.StacksBridge.Analytification
