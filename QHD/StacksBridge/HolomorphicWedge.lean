import QHD.StacksBridge.HolomorphicModule

/-! # The exterior product of two holomorphic one-forms on a surface -/

noncomputable section

open TopologicalSpace
open scoped ContDiff

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 280000

def wedgeCoefficient (a b : PlaneDual) : ℂ :=
  a axisX * b axisY - b axisX * a axisY

theorem wedgeCoefficient_pull (J : PlaneEnd) (a b : PlaneDual) :
    volumeLaw.pull J (wedgeCoefficient a b) =
      wedgeCoefficient (covectorLaw.pull J a) (covectorLaw.pull J b) :=
  (jacC_comp J (a.prod b)).symm

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V] {U : Opens V}

theorem readForm_wedge (a b : U → PlaneDual) (i : V) :
    readForm volumeLaw (fun x => wedgeCoefficient (a x) (b x)) i =
      fun z => wedgeCoefficient (readForm covectorLaw a i z) (readForm covectorLaw b i z) := by
  funext z
  by_cases h : (surfaceChart i).symm z ∈ U
  · simp only [readForm, dif_pos h, wedgeCoefficient_pull]
  · simp [readForm, h, wedgeCoefficient]

def holoWedge (a b : formsOver covectorLaw U) : formsOver volumeLaw U :=
  ⟨fun x => wedgeCoefficient (a.val x) (b.val x), by
    intro i x hx hi
    rw [readForm_wedge]
    have ha := a.property i x hx hi
    have hb := b.property i x hx hi
    exact ((ha.clm_apply (contDiffAt_const (c := axisX))).mul
      (hb.clm_apply (contDiffAt_const (c := axisY)))).sub
        ((hb.clm_apply (contDiffAt_const (c := axisX))).mul
          (ha.clm_apply (contDiffAt_const (c := axisY))))⟩

theorem holoWedge_add_left (a b c : formsOver covectorLaw U) :
    holoWedge (a + b) c = holoWedge a c + holoWedge b c := by
  apply Subtype.ext
  funext x
  change wedgeCoefficient (a.val x + b.val x) (c.val x) =
    wedgeCoefficient (a.val x) (c.val x) + wedgeCoefficient (b.val x) (c.val x)
  simp [wedgeCoefficient] <;> ring

theorem holoWedge_add_right (a b c : formsOver covectorLaw U) :
    holoWedge a (b + c) = holoWedge a b + holoWedge a c := by
  apply Subtype.ext
  funext x
  change wedgeCoefficient (a.val x) (b.val x + c.val x) =
    wedgeCoefficient (a.val x) (b.val x) + wedgeCoefficient (a.val x) (c.val x)
  simp [wedgeCoefficient] <;> ring

theorem holoWedge_smul_left (r : holoRing U) (a b : formsOver covectorLaw U) :
    holoWedge (r • a) b = r • holoWedge a b := by
  apply Subtype.ext
  funext x
  change wedgeCoefficient (r.val x • a.val x) (b.val x) =
    r.val x * wedgeCoefficient (a.val x) (b.val x)
  simp [wedgeCoefficient] <;> ring

theorem holoWedge_smul_right (r : holoRing U) (a b : formsOver covectorLaw U) :
    holoWedge a (r • b) = r • holoWedge a b := by
  apply Subtype.ext
  funext x
  change wedgeCoefficient (a.val x) (r.val x • b.val x) =
    r.val x * wedgeCoefficient (a.val x) (b.val x)
  simp [wedgeCoefficient] <;> ring

theorem holoWedge_self (a : formsOver covectorLaw U) : holoWedge a a = 0 := by
  apply Subtype.ext
  funext x
  exact sub_self _

theorem holoWedge_restrict {D : Opens V} (h : D ≤ U) (a b : formsOver covectorLaw U) :
    restrictForm volumeLaw h (holoWedge a b) =
      holoWedge (U := D) (restrictForm covectorLaw h a) (restrictForm covectorLaw h b) :=
  rfl

end QHD.StacksBridge.HodgeComparison
