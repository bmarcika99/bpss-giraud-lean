import QHD.StacksBridge.ComplexPointTopology
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Fintype.Sum

/-! # Local holomorphic expressions in regular functions

A function on the complex points is analytic if near each point it is
a holomorphic function of finitely many local regular functions. We use
the same complex differentiability convention as the surface complex.
Since these are functions on points, this describes the reduced space.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology ContDiff

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 280000

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S}

abbrev Parameter (x : Point p b) :=
  Σ U : {U : X.Opens // center x ∈ U}, ↥Γ(X,U.val)

variable {x : Point p b} {ι : Type}

/-- The values off the domain do not enter any germ. -/
def readParameter (a : Parameter x) (y : Point p b) : ℂ := by
  classical
  exact if h : center y ∈ a.1.val then value y.hom h a.2 else 0

theorem readParameter_eq (a : Parameter x) (y : Point p b) (h : center y ∈ a.1.val) :
    readParameter a y = value y.hom h a.2 := by
  classical
  unfold readParameter
  rw [dif_pos h]

theorem readParameter_continuous (a : Parameter x) : ContinuousAt (readParameter a) x := by
  apply continuousAt_def.mpr
  intro B hB
  obtain ⟨D, hDB, ho, hd⟩ := mem_nhds_iff.mp hB
  rw [readParameter_eq a x a.1.property] at hd
  refine Filter.mem_of_superset ((window_open p b a.1.val a.2 ho).mem_nhds
    (show x ∈ window p b a.1.val a.2 D from ⟨a.1.property, hd⟩)) ?_
  rintro y ⟨hy, h⟩
  change readParameter a y ∈ B
  rw [readParameter_eq a y hy]
  exact hDB h

def readTuple (a : ι → Parameter x) (y : Point p b) (i : ι) : ℂ :=
  readParameter (a i) y

theorem readTuple_continuous (a : ι → Parameter x) : ContinuousAt (readTuple a) x :=
  continuousAt_pi.mpr fun i => readParameter_continuous (a i)

variable {D W : Opens (Point p b)} {f g : D → ℂ}

def HasExpression (f : D → ℂ) (x : Point p b) : Prop :=
  ∃ (ι : Type) (fin : Fintype ι) (a : ι → Parameter x) (G : (ι → ℂ) → ℂ),
    letI := fin
    ContDiffAt ℂ ∞ G (readTuple a x) ∧
      ∀ᶠ y in 𝓝 x, ∀ h : y ∈ D, f ⟨y, h⟩ = G (readTuple a y)

def IsAnalyticSection (f : D → ℂ) : Prop := ∀ x ∈ D, HasExpression f x

theorem expression_congr {g : W → ℂ} (hf : HasExpression f x)
    (e : ∀ᶠ y in 𝓝 x, ∀ h : y ∈ W, ∃ k : y ∈ D, g ⟨y, h⟩ = f ⟨y, k⟩) :
    HasExpression g x := by
  obtain ⟨ι, fin, a, G, hG, eq⟩ := hf
  refine ⟨ι, fin, a, G, hG, ?_⟩
  filter_upwards [e, eq] with y hy he
  intro h
  obtain ⟨k, hk⟩ := hy h
  exact hk.trans (he k)

theorem expression_continuous (hf : HasExpression f x) (h : x ∈ D) :
    ContinuousAt f ⟨x, h⟩ := by
  obtain ⟨ι, fin, a, G, hG, eq⟩ := hf
  let z : D := ⟨x, h⟩
  have hrt : ContinuousAt (fun t : D => readTuple a t.val) z := by
    exact (readTuple_continuous a).comp_of_eq
      continuous_subtypeVal.continuousAt rfl
  have hc : ContinuousAt (fun t : D => G (readTuple a t.val)) z := by
    exact hG.continuousAt.comp_of_eq hrt rfl
  apply hc.congr
  have ht : Tendsto (Subtype.val : D → Point p b) (𝓝 z) (𝓝 x) := continuous_subtypeVal.tendsto z
  exact (ht.eventually eq).mono fun t e => (e t.property).symm

theorem analytic_continuous (hf : IsAnalyticSection f) : Continuous f :=
  continuous_iff_continuousAt.mpr fun z => expression_continuous (hf z.val z.property) z.property

theorem analytic_constant (D : Opens (Point p b)) (c : ℂ) :
    IsAnalyticSection (fun _ : D => c) := by
  intro x _
  exact ⟨Empty, inferInstance, Empty.elim, fun _ => c, contDiffAt_const,
    Eventually.of_forall fun _ _ => rfl⟩

theorem analytic_regular (p : X ⟶ S) (b : complexSpec ⟶ S) (U : X.Opens) (s : Γ(X,U)) :
    IsAnalyticSection (evaluate p b U s) := by
  intro x hx
  let a : Parameter x := ⟨⟨U, hx⟩, s⟩
  exact ⟨Unit, inferInstance, fun _ => a, fun z => z (),
    contDiffAt_apply ℂ (fun _ : Unit => ℂ) () _,
    Eventually.of_forall fun y hy => (readParameter_eq a y hy).symm⟩

theorem analytic_binary (hf : IsAnalyticSection f) (hg : IsAnalyticSection g)
    (m : ℂ → ℂ → ℂ) (hm : ∀ (I : Type) [Fintype I] (u v : (I → ℂ) → ℂ) (z : I → ℂ),
      ContDiffAt ℂ ∞ u z → ContDiffAt ℂ ∞ v z →
        ContDiffAt ℂ ∞ (fun w => m (u w) (v w)) z) :
    IsAnalyticSection (fun z => m (f z) (g z)) := by
  intro x hx
  obtain ⟨I, hI, a, F, hF, eF⟩ := hf x hx
  obtain ⟨J, hJ, c, G, hG, eG⟩ := hg x hx
  letI : Fintype I := hI
  letI : Fintype J := hJ
  let d : I ⊕ J → Parameter x := Sum.elim a c
  let l := fun z : I ⊕ J → ℂ => fun i : I => z (Sum.inl i)
  let r := fun z : I ⊕ J → ℂ => fun j : J => z (Sum.inr j)
  let z := readTuple d x
  have hl : ContDiffAt ℂ ∞ l z :=
    contDiffAt_pi.mpr fun i => contDiffAt_apply ℂ (fun _ : I ⊕ J => ℂ) (Sum.inl i) z
  have hr : ContDiffAt ℂ ∞ r z :=
    contDiffAt_pi.mpr fun j => contDiffAt_apply ℂ (fun _ : I ⊕ J => ℂ) (Sum.inr j) z
  have h₁ : ContDiffAt ℂ ∞ (F ∘ l) z := hF.comp z hl
  have h₂ : ContDiffAt ℂ ∞ (G ∘ r) z := hG.comp z hr
  refine ⟨I ⊕ J, inferInstance, d, fun w => m (F (l w)) (G (r w)),
    hm (I ⊕ J) (F ∘ l) (G ∘ r) z h₁ h₂, ?_⟩
  filter_upwards [eF, eG] with y hy hy'
  intro h
  exact congrArg₂ m (hy h) (hy' h)

theorem analytic_add (hf : IsAnalyticSection f) (hg : IsAnalyticSection g) :
    IsAnalyticSection (f + g) :=
  analytic_binary hf hg (· + ·) (by intro I inst u v z a c; exact a.add c)

theorem analytic_mul (hf : IsAnalyticSection f) (hg : IsAnalyticSection g) :
    IsAnalyticSection (f * g) :=
  analytic_binary hf hg (· * ·) (by intro I inst u v z a c; exact a.mul c)

theorem analytic_neg (hf : IsAnalyticSection f) : IsAnalyticSection (-f) := by
  have e : -f = (fun _ : D => (-1 : ℂ)) * f := by
    funext z
    exact (neg_one_mul (f z)).symm
  rw [e]
  exact analytic_mul (analytic_constant _ _) hf

theorem analytic_inverse (hf : IsAnalyticSection f) (hn : ∀ z, f z ≠ 0) :
    IsAnalyticSection (fun z => (f z)⁻¹) := by
  intro x hx
  obtain ⟨I, fin, a, F, hF, e⟩ := hf x hx
  have h : F (readTuple a x) ≠ 0 := by
    rw [← e.self_of_nhds hx]
    exact hn _
  refine ⟨I, fin, a, fun z => (F z)⁻¹, hF.inv h, ?_⟩
  exact e.mono fun y hy k => congrArg Inv.inv (hy k)

end QHD.StacksBridge.Analytification
