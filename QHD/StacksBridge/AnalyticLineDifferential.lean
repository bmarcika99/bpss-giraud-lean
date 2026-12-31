import QHD.StacksBridge.AnalyticLineSmooth

/-! # Dolbeault differentials with coefficients in a holomorphic line -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace IsManifold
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

def Compatible (d : SmoothOperator R S) : Prop :=
  ∀ {g : CPlane → ℂ} {a : CPlane → E} {z : CPlane},
    ContDiffAt ℂ ∞ g z → ContDiffAt ℝ ∞ a z →
      d.run (fun y => g y • a y) z = g z • d.run a z

theorem scalar_bar (v : CPlane) {g a : CPlane → ℂ} {z : CPlane}
    (hg : ContDiffAt ℂ ∞ g z) (ha : ContDiffAt ℝ ∞ a z) :
    bar v (fun y => g y • a y) z = g z • bar v a z := by
  rw [bar_product v (hg.restrict_scalars ℝ) ha,bar_holomorphic v hg,zero_smul,add_zero]

theorem first_compatible : Compatible (firstOp function_regular) := by
  intro g a z hg ha
  exact Prod.ext (scalar_bar axisX hg ha) (scalar_bar axisY hg ha)

theorem last_compatible : Compatible (lastOp function_regular) := by
  intro g a z hg ha
  change bar axisX (fun y => g y • (a y).2) z - bar axisY (fun y => g y • (a y).1) z =
    g z • (bar axisX (fun y => (a y).2) z - bar axisY (fun y => (a y).1) z)
  rw [scalar_bar axisX hg ha.snd,scalar_bar axisY hg ha.fst,smul_sub]

variable [IsManifold 𝓘(ℂ,CPlane) ∞ V] {d : SmoothOperator R S}

theorem smooth_d_mul (h : Compatible d) (g : holoRing B) (a : smoothModule R B) :
    smoothDifferential d B (mulSmooth g a) = mulSmooth g (smoothDifferential d B a) := by
  apply Subtype.ext
  funext y
  have hy := mem_chart_source CPlane y.val
  change d.run (readSmooth R (fun x => g.val x • a.val x) y.val) (surfaceChart y.val y.val) =
    g.val y • d.run (readSmooth R a.val y.val) (surfaceChart y.val y.val)
  rw [read_mul,h (g.property y.val y.val y.property hy) (a.property y.val y.val y.property hy),
    readForm_self functionLaw g.val y.property]

def diffValue (d : SmoothOperator R S) (a : C.sections R B) (y : B) : F :=
  (smoothDifferential d _ (C.readLine y.val a)).val ⟨y.val,y.property,C.mem y.val⟩

theorem diffValue_read (h : Compatible d) (a : C.sections R B) (i : V) :
    C.localValue i (C.diffValue d a) =
      (smoothDifferential d _ (C.readLine i a)).val := by
  funext y
  let W := (B ⊓ C.dom i) ⊓ C.dom y.val
  have l : W ≤ B := inf_le_left.trans inf_le_left
  have k : W ≤ C.dom i := inf_le_left.trans inf_le_right
  have j : W ≤ C.dom y.val := inf_le_right
  let z : W := ⟨y.val,y.property,C.mem y.val⟩
  have e := congrArg (smoothDifferential d W)
    (C.onFrame_change k j (C.restrictLine R l a))
  rw [smooth_d_mul h,C.onFrame_res,C.onFrame_res,smoothDifferential_restrict,
    smoothDifferential_restrict] at e
  exact congrArg (fun t : smoothModule S W => t.val z) e.symm

def diff (h : Compatible d) (B : Opens V) :
    C.sections R B →ₗ[↥(holoRing B)] C.sections S B where
  toFun a := ⟨C.diffValue d a, by
    intro i
    rw [C.diffValue_read h]
    exact (smoothDifferential d _ (C.readLine i a)).property⟩
  map_add' a b := by
    apply Subtype.ext
    funext y
    have e : C.readLine y.val (a+b) = C.readLine y.val a + C.readLine y.val b :=
      Subtype.ext (funext fun _ => smul_add _ _ _)
    change C.diffValue d (a+b) y = C.diffValue d a y + C.diffValue d b y
    unfold diffValue
    rw [e,map_add] <;> rfl
  map_smul' c a := by
    apply Subtype.ext
    funext y
    let g := restrictHolo (inf_le_left : B ⊓ C.dom y.val ≤ B) c
    have e : C.readLine y.val (c • a) = mulSmooth g (C.readLine y.val a) := by
      apply Subtype.ext
      funext t
      exact smul_comm
        ((C.changeOfFrame y.val t.val).val ⟨t.val,C.mem t.val,t.property.2⟩)
        (g.val t) (a.val ⟨t.val,t.property.1⟩)
    change C.diffValue d (c • a) y = c.val y • C.diffValue d a y
    unfold diffValue
    rw [e,smooth_d_mul h] <;> rfl

theorem read_diff (h : Compatible d) (a : C.sections R B) (i : V) :
    C.readLine i (C.diff h B a) = smoothDifferential d _ (C.readLine i a) :=
  Subtype.ext (C.diffValue_read h a i)

theorem diff_frame (h : Compatible d) (k : B ≤ C.dom i) (a : C.sections R B) :
    C.onFrame k (C.diff h B a) = smoothDifferential d B (C.onFrame k a) := by
  unfold onFrame
  rw [C.read_diff h,smoothDifferential_restrict]

theorem diff_res (h : Compatible d) (k : A ≤ B) (a : C.sections R B) :
    C.diff h A (C.restrictLine R k a) = C.restrictLine S k (C.diff h B a) := by
  apply Subtype.ext
  funext y
  exact congrArg (fun t : smoothModule S (A ⊓ C.dom y.val) =>
    t.val ⟨y.val,y.property,C.mem y.val⟩)
    (smoothDifferential_restrict d (inf_le_inf k (le_refl (C.dom y.val)))
      (C.readLine y.val a))

end LineCover

end QHD.StacksBridge.Analytification
