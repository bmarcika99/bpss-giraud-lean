import QHD.StacksBridge.EquationProduct
import QHD.StacksBridge.SheafComponentSequence

/-! # The polynomial coordinates of a global field on one branch

Read the derivative of the coordinate and the logarithmic derivative
of the equation after dividing by the full cycle. The construction is
independent of the affine lift through the component cokernel.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules} {W : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U U' : X.affineOpens}
    {i j : ι} {M : Intersection ι}

variable [Algebra K Γ(X,U.val)] {B : FramedOpen ρ f E O S L atlas U}

/-- The operator and its compatibility are supplied below by the
existing SNC presentation. The coordinate choice concerns functions. -/
structure AxisPatch (B : FramedOpen ρ f E O S L atlas U)
    [Algebra K Γ(X,U.val)] where
  x : ι → Γ(X,U.val)
  axis : ∀ i, AffineAxis K (x i)
  δ : Γ(S,U.val) →ₗ[Γ(X,U.val)] Derivation K Γ(X,U.val) Γ(X,U.val)
  base : ∀ k, B.ringData.j (algebraMap K Γ(X,U.val) k) = algebraMap K H k
  meets : ∀ i, B.ringData.places.meets i
  equation : ∀ i t, t ∈ (E i).ideal U ↔ x i ∣ t
  loc : ∀ i, (atlas.branch i).chart.LocalValues B.ringData.j
  second : ∀ i, ∃ t ∈ (atlas.branch i).chart.R,
    (atlas.branch i).chart.X t = 0 ∧ (atlas.branch i).chart.Y t = 1
  log : ∀ v i, x i ∣ δ v (x i)
  action : ∀ v r, B.ringData.j (δ v r) = P.action (B.fields.matrix.eval v) (B.ringData.j r)

namespace AxisPatch

variable (D : AxisPatch B)

abbrev weight (W : ICycle ι) := B.ringData.j (equationProduct D.x W)

theorem generator (hW : 0 ≤ W) (i : ι) :
    (atlas.branch i).chart.Generator (W i) (D.weight W) :=
  B.ringData.generator D.x D.equation (D.meets i) hW

theorem unit (i : ι) :
    ∃ u r : H, u ∈ (atlas.branch i).chart.R ∧ r ∈ (atlas.branch i).chart.R ∧
      u*r = 1 ∧ B.ringData.j (D.x i) = (atlas.branch i).chart.x * u :=
  (B.ringData.cartier i).equation (D.meets i) B.ringData.normal.scalar (D.equation i)

theorem equation_ne (i : ι) : B.ringData.j (D.x i) ≠ 0 := by
  obtain ⟨u,r,_,_,e,eq⟩ := D.unit i
  rw [eq]
  exact mul_ne_zero (atlas.branch i).chart.hx (left_ne_zero_of_mul_eq_one e)

theorem kernel (i : ι) (t : Γ(X,U.val)) :
    (D.axis i).proj t = 0 ↔ (atlas.branch i).chart.vanishes (B.ringData.j t) := by
  rw [(D.axis i).kernel,← D.equation,B.ringData.mem_iff_vanishes (D.meets i)]

include D in
theorem regular (i : ι) (r : Γ(X,U.val)) : B.ringData.j r ∈ (atlas.branch i).chart.R :=
  B.ringData.normal.regular r (.inl ⟨i,D.meets i⟩)

theorem product_mem (W : ICycle ι) :
    equationProduct D.x W ∈ (integralCycleIdeal E W).ideal U := by
  have mem (F : Finset ι) : (∏ k ∈ F, D.x k ^ (W k).toNat) ∈
      (∏ k ∈ F, E k ^ (W k).toNat).ideal U := by
    induction F using Finset.induction_on with
    | empty => rw [Finset.prod_empty,Finset.prod_empty]; exact Submodule.mem_top
    | @insert k F hk ih =>
      rw [Finset.prod_insert hk,Finset.prod_insert hk]
      have hx : D.x k ^ (W k).toNat ∈ ((E k) ^ (W k).toNat).ideal U := by
        rw [Scheme.IdealSheafData.ideal_pow]
        exact Ideal.pow_mem_pow ((D.equation k _).mpr (dvd_refl _)) _
      exact Submodule.mul_mem_mul hx ih
  exact mem Finset.univ

theorem top_mem (hW : 0 ≤ W) (i : ι) :
    (atlas.branch i).chart.top (W i) (D.weight W) ∈ (atlas.branch i).chart.R := by
  rw [Chart.top_formula (atlas.det i)]
  exact (B.ringData.compute hW _).mp ⟨_,D.product_mem W,rfl⟩ (.inl ⟨i,D.meets i⟩)

def Lift (W : ICycle ι) (i : ι) (y : fieldH ρ f 0 (onComponent E S W i))
    (v : Γ(S,U.val)) : Prop :=
  ∃ z : fieldSections ρ f (twisted E S W) U.val,
    B.fields.rep W z = D.weight W • B.fields.matrix.eval v ∧
    projectBranch ρ f E S W i U.val z = atOpen ρ f _ U.val y

def Reads (W : ICycle ι) (i : ι) (y : fieldH ρ f 0 (onComponent E S W i))
    (p q : Polynomial K) : Prop :=
  ∃ (v : Γ(S,U.val)) (b : Γ(X,U.val)), D.Lift W i y v ∧ D.δ v (D.x i) = D.x i * b ∧
    (D.axis i).proj (D.δ v (D.axis i).z) = p ∧ (D.axis i).proj b = q

variable {D} {y y' : fieldH ρ f 0 (onComponent E S W i)}
    {p q p' q' : Polynomial K} {v v' : Γ(S,U.val)}

theorem Reads.add (h : D.Reads W i y p q) (h' : D.Reads W i y' p' q') :
    D.Reads W i (y+y') (p+p') (q+q') := by
  obtain ⟨v,b,⟨z,hz,ez⟩,hb,rfl,rfl⟩ := h
  obtain ⟨v',b',⟨z',hz',ez'⟩,hb',rfl,rfl⟩ := h'
  refine ⟨v+v',b+b',⟨z+z',?_,?_⟩,?_,?_,map_add _ _ _⟩
  · rw [map_add,hz,hz',map_add,smul_add]
  · rw [map_add,ez,ez',map_add]
  · rw [map_add,mul_add,← hb,← hb'] <;> rfl
  · rw [map_add,← map_add (D.axis i).proj] <;> rfl

theorem Reads.smul (h : D.Reads W i y p q) (c : K) :
    D.Reads W i (c • y) (c • p) (c • q) := by
  obtain ⟨v,b,⟨z,hz,ez⟩,hb,rfl,rfl⟩ := h
  let t := algebraMap K Γ(X,U.val) c
  have hc (r : Γ(X,U.val)) : (D.axis i).proj (t*r) = c • (D.axis i).proj r := by
    unfold t
    rw [map_mul,AlgHom.commutes,Algebra.smul_def]
  refine ⟨t • v,t*b,⟨c • z,?_,?_⟩,?_,?_,hc b⟩
  · rw [map_smul,hz,B.fields.matrix.eval_smul,show B.ringData.j t = _ from D.base c]
    rw [IsScalarTower.algebraMap_smul H,smul_comm c (D.weight W)]
  · rw [map_smul,ez,map_smul]
  · rw [map_smul]
    change t * D.δ v (D.x i) = D.x i * (t*b)
    rw [hb,mul_left_comm]
  · rw [map_smul]
    exact hc _

variable [S.IsCoherent]

theorem lift_of_branch (D : AxisPatch B) (z : Γ(twisted E S W,U.val))
    (hz : Forest.branch E S W U i z = atOpen ρ f _ U.val y)
    (hv : equationProduct D.x W • v =
      (cycleTwistι (integralCycleIdeal E W) S).app U.val z) :
    D.Lift W i y v := by
  refine ⟨z,?_,hz⟩
  exact (congrArg B.fields.matrix.eval hv.symm).trans (B.fields.matrix.eval_smul _ v)

theorem lift_exists (D : AxisPatch B) (W : ICycle ι) (i : ι)
    (y : fieldH ρ f 0 (onComponent E S W i)) : ∃ v, D.Lift W i y v := by
  obtain ⟨z,hz⟩ := Forest.πD_onto E S W (basisCycle i) U (atOpen ρ f _ U.val y)
  obtain ⟨v,hv⟩ := divide_product (S := S) E U D.x D.equation W z
  exact ⟨v,D.lift_of_branch z hz hv⟩

theorem Lift.agree (h : D.Lift W i y v) (h' : D.Lift W i y v') (hW : 0 ≤ W) :
    (atlas.branch i).chart.Agrees (B.fields.matrix.eval v) (B.fields.matrix.eval v') 1 := by
  obtain ⟨z,hz,ez⟩ := h
  obtain ⟨t,ht,et⟩ := h'
  have e := (B.fields_eq hW i z t).mp (ez.trans et.symm) (D.meets i)
  rw [hz,ht] at e
  apply (D.generator hW i).compare (atlas.det i)
  · rw [one_mul]; exact e.1
  · rw [one_mul]; exact e.2

theorem Reads.unique (h : D.Reads W i y p q) (h' : D.Reads W i y p' q') (hW : 0 ≤ W) :
    p = p' ∧ q = q' := by
  obtain ⟨v,b,hv,hb,rfl,rfl⟩ := h
  obtain ⟨v',b',hv',hb',rfl,rfl⟩ := h'
  have e := hv.agree hv' hW
  constructor
  · rw [← sub_eq_zero,← map_sub,D.kernel,map_sub,D.action,D.action]
    simpa only [one_mul] using e.action (atlas.det i) (D.regular i (D.axis i).z)
  · rw [← sub_eq_zero,← map_sub,D.kernel,map_sub]
    obtain ⟨u,r,hu,hr,hur,eq⟩ := D.unit i
    apply e.logarithmic (atlas.det i) (atlas.branch i).adapted hu hr hur
    rw [← eq,← D.action,← D.action,hb,hb',map_mul,map_mul,one_mul,mul_sub]

theorem maps (D : AxisPatch B) (hW : 0 ≤ W) (i : ι) :
    ∃ p q : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] Polynomial K,
      ∀ y, D.Reads W i y (p y) (q y) := by
  have ex (y : fieldH ρ f 0 (onComponent E S W i)) :
      ∃ p q, D.Reads W i y p q := by
    obtain ⟨v,hv⟩ := D.lift_exists W i y
    obtain ⟨b,hb⟩ := D.log v i
    exact ⟨_,_,v,b,hv,hb,rfl,rfl⟩
  choose p q h using ex
  exact ⟨{ toFun := p
           map_add' := fun x y => ((h _).unique ((h x).add (h y)) hW).1
           map_smul' := fun c x => ((h _).unique ((h x).smul c) hW).1 },
         { toFun := q
           map_add' := fun x y => ((h _).unique ((h x).add (h y)) hW).2
           map_smul' := fun c x => ((h _).unique ((h x).smul c) hW).2 },h⟩

theorem Reads.zero (h : D.Reads W i y 0 0) (hW : 0 ≤ W) :
    atOpen ρ f _ U.val y = 0 := by
  obtain ⟨v,b,⟨z,hz,ez⟩,hb,ha,hb'⟩ := h
  let C := (atlas.branch i).chart
  have hr : C.regular 0 (B.fields.matrix.eval v) :=
    B.regular_field v (.inl ⟨i,D.meets i⟩)
  have hl := Chart.tangent_vanishes (v := B.fields.matrix.eval v) (atlas.det i) (D.loc i) (D.second i)
    (D.axis i) (D.δ v) ⟨b,hb⟩ (D.action v) (D.kernel i) ha
  obtain ⟨u,r,hu,hr',hur,eq⟩ := D.unit i
  have he : P.action (B.fields.matrix.eval v) (C.x*u) = (C.x*u) * B.ringData.j b := by
    rw [← eq,← D.action,hb,map_mul]
  have hn := Chart.normal_vanishes (atlas.det i) (atlas.branch i).adapted
    hr hl hu hr' hur he ((D.kernel i b).mp hb')
  have hd := D.top_mem hW i
  rw [← ez,B.fields.branch_zero_iff hW]
  intro _
  rw [hz,Rows.fields_test,Chart.regular_step,Chart.scaled_left (atlas.det i),Chart.scaled_right (atlas.det i)]
  exact ⟨hl.mul hd,hn.mul hd⟩

theorem Reads.vertical [O.IsCoherent] (h : D.Reads W i y p q) (hW : 0 ≤ W)
    (m : B.Inclusion W i) (w : fieldSections ρ f (onComponent E O W i) U.val)
    (e : atOpen ρ f _ U.val y = m.map w) : p = 0 := by
  obtain ⟨v,b,⟨z,hz,ez⟩,hb,rfl,_⟩ := h
  obtain ⟨t,rfl⟩ := projectBranch_onto ρ f E O W i U w
  have hl := ((m.graph z t).mp (ez.trans e) (D.meets i)).1
  rw [hz,Chart.scaled_left (atlas.det i)] at hl
  rw [D.kernel,D.action]
  exact Chart.vertical_action (atlas.det i) (atlas.branch i).adapted
    (B.regular_field v (.inl ⟨i,D.meets i⟩)) ((D.generator hW i).cancel hl)
    (D.regular i (D.axis i).z)

end AxisPatch
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.AxisPatch.maps
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.Reads.zero
#print axioms QHD.StacksBridge.OpenCech.AxisPatch.Reads.vertical
