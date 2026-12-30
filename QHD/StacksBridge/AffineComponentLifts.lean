import QHD.StacksBridge.RationalLayerModels
import QHD.StacksBridge.ComponentCohomology
import QHD.Log.DualDeterminant

/-! # Lifting from an actual component on an affine open

Both surjections use OpenCech.lift_affine, hence Stacks affine vanishing.
First lift through the tangent quotient on the component. Then lift from
the component to the surface, before any effective twists are added. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {i : ι} {t : ComponentSequences E O S L}

abbrev toBranch (E : ι → X.IdealSheafData) (F : X.Modules) (i : ι) :
    twisted E F 0 ⟶ onComponent E F 0 i :=
  cokernel.π (C := X.Modules)
    (cycleTwistι (integralCycleIdeal E (basisCycle i)) (twisted E F 0))

theorem branch_onto (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (i : ι) (U : X.affineOpens) : Function.Surjective ((toBranch E F i).app U.val) := by
  let T := twisted E F 0
  let I := integralCycleIdeal E (basisCycle i)
  letI : T.IsQuasicoherent := twisted_qc E F 0
  letI : (cycleTwist I T).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 T
  have he := ShortComplex.shortExact_mk_cokernel_π (C := X.Modules) (cycleTwistι I T)
  exact lift_affine he U.property

theorem tangent_onto [O.IsCoherent] (t : ComponentSequences E O S L)
    (i : ι) (U : X.affineOpens) :
    Function.Surjective ((t 0 i le_rfl).tangent.app U.val) := by
  letI := twisted_qc E O 0
  letI : (onComponent E O 0 i).IsQuasicoherent := by
    unfold onComponent onCycle
    infer_instance
  exact lift_affine (t 0 i le_rfl).exactness U.property

theorem at_zero_onto (E : ι → X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (U : X.affineOpens) :
    Function.Surjective ((cycleTwistι (integralCycleIdeal E 0) F).app U.val) := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  rw [integralCycleIdeal_zero]
  letI : IsIso (cycleTwistι 1 F) := unit_twist_iso F
  exact (AddCommGrpCat.epi_iff_surjective ((cycleTwistι 1 F).app U.val)).mp inferInstance

namespace FramedOpen
variable (B : FramedOpen ρ f E O S L atlas U)

/-- The generator concerns only the untwisted line on the affine part of
the curve. No trivialization on a complete component is required. -/
def Cyclic (E : ι → X.IdealSheafData) (L : X.Modules) (U : X.affineOpens) (i : ι) : Prop :=
  ∃ g : Γ(onComponent E L 0 i,U.val), ∀ z : Γ(onComponent E L 0 i,U.val),
    ∃ c : Γ(X,U.val), z = c • g

/-- Only two comparisons with the given normal sequence at B = 0.
The normal test is needed just for the class of the unit. -/
structure Agreement (t : ComponentSequences E O S L) (i : ι) : Prop where
  normal_unit : ∀ (x : Γ(twisted E S 0,U.val)) (w : Γ(twisted E O 0,U.val)),
    (cycleTwistι (integralCycleIdeal E 0) O).app U.val w = B.unit.symm 1 →
    (toBranch E S i).app U.val x =
      (t 0 i le_rfl).normal.app U.val ((toBranch E O i).app U.val w) →
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right 0 (B.fields.rep 0 x) - 1)
  tangent : ∀ (x : Γ(twisted E S 0,U.val)) (y : Γ(twisted E L 0,U.val)),
    (t 0 i le_rfl).tangent.app U.val ((toBranch E S i).app U.val x) =
      (toBranch E L i).app U.val y →
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 (B.fields.rep 0 x) -
      (atlas.branch i).chart.scalar 0 (B.line.rep 0 y))

theorem left_smul (C : Chart P) (c : Γ(X,U.val)) (x : Γ(twisted E S 0,U.val)) :
    C.left 0 (B.fields.rep 0 (c • x)) = B.ringData.j c * C.left 0 (B.fields.rep 0 x) := by
  let m := cycleTwistι (integralCycleIdeal E 0) S
  change C.left 0 (B.fields.matrix.eval (m.app U.val (c • x))) =
    B.ringData.j c * C.left 0 (B.fields.matrix.eval (m.app U.val x))
  rw [Scheme.Modules.Hom.app_smul,B.fields.matrix.eval_smul]
  let v := B.fields.matrix.eval (m.app U.val x)
  let a := B.ringData.j c
  change C.toFrame.scale 0 * (C.X P.ξ * (a*v.1) + C.X P.η * (a*v.2)) =
    a * (C.toFrame.scale 0 * (C.X P.ξ * v.1 + C.X P.η * v.2))
  ring

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem normal_lift (a : B.Agreement t i) :
    ∃ n : H × H, B.ringData.places.fits (Rows.fields P) 0 n ∧
      (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 n) ∧
      (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right 0 n - 1) := by
  obtain ⟨w,hw⟩ := at_zero_onto E O U (B.unit.symm 1)
  obtain ⟨x,hx⟩ := branch_onto E S i U
    ((t 0 i le_rfl).normal.app U.val ((toBranch E O i).app U.val w))
  have hz : (t 0 i le_rfl).tangent.app U.val ((toBranch E S i).app U.val x) =
      (toBranch E L i).app U.val 0 := by
    rw [hx,← comp_apply,(t 0 i le_rfl).zero,map_zero] <;> rfl
  have hl := a.tangent x 0 hz
  have h0 : B.line.rep 0 (0 : Γ(twisted E L 0,U.val)) = 0 := map_zero (B.line.rep 0)
  rw [h0,Chart.scalar,mul_zero,sub_zero] at hl
  exact ⟨B.fields.rep 0 x,(B.fields.range_iff le_rfl _).mp ⟨x,rfl⟩,
    hl,a.normal_unit x w hw hx⟩

theorem companion (a : B.Agreement t i) (h : Cyclic E L U i) :
    ∃ v : H × H, B.ringData.places.fits (Rows.fields P) 0 v ∧
      ∀ k, ∃ c : Γ(X,U.val), (atlas.branch i).chart.vanishes
        (B.ringData.j c * (atlas.branch i).chart.left 0 v -
          (atlas.branch i).chart.scalar 0 (B.line.matrix.vec k)) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨z,hz⟩ := tangent_onto t i U g
  obtain ⟨x,hx⟩ := branch_onto E S i U z
  refine ⟨B.fields.rep 0 x,(B.fields.range_iff le_rfl _).mp ⟨x,rfl⟩,?_⟩
  intro k
  obtain ⟨y,hy⟩ := at_zero_onto E L U (B.line.matrix.col k)
  obtain ⟨c,hc⟩ := hg ((toBranch E L i).app U.val y)
  have he : B.line.rep 0 y = B.line.matrix.vec k := by
    change B.line.matrix.eval ((cycleTwistι (integralCycleIdeal E 0) L).app U.val y) = _
    rw [hy,B.line.matrix.eval_col]
  refine ⟨c,?_⟩
  rw [← B.left_smul,← he]
  apply a.tangent
  rw [Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul,hx,hz,hc]

theorem pair (a : B.Agreement t i) (h : Cyclic E L U i)
    (hi : B.ringData.places.meets i) : B.ringData.places.HasPair i := by
  obtain ⟨n,hn,hl,hr⟩ := B.normal_lift a
  obtain ⟨v,hv,coeff⟩ := B.companion a h
  exact B.line.matrix.pair_of_columns hi B.ringData.normal.scalar v n hv hn hl hr coeff

end FramedOpen
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.branch_onto
#print axioms QHD.StacksBridge.OpenCech.tangent_onto
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.pair
