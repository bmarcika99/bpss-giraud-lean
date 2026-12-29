import QHD.Log.TangentResidue
import QHD.StacksBridge.NormalOnQuotient

/-! # The tangent projection on affine component sections

The map is independent of the regular pair. It is onto on an affine
and its kernel is exactly the image of the normal inclusion. -/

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
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {i : ι} {t : ComponentSequences E O S L}

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

structure Tangent (W : ICycle ι) (i : ι) where
  map : fieldSections ρ f (onComponent E S W i) U.val →ₗ[K]
    fieldSections ρ f (onComponent E L W i) U.val
  graph : ∀ x y, map (projectBranch ρ f E S W i U.val x) =
    projectBranch ρ f E L W i U.val y ↔
    (B.ringData.places.meets i → (atlas.branch i).chart.vanishes
      ((atlas.branch i).chart.left (W i) (B.fields.rep W x) -
       (atlas.branch i).chart.scalar (W i) (B.line.rep W y)))

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem tangent_exists (hW : 0 ≤ W) (a : B.ringData.places.HasPair i) :
    Nonempty (B.Tangent W i) := by
  obtain ⟨g,hg,e⟩ := a
  obtain ⟨l,hl⟩ := branch_split ρ f E S W i U
  have lift (z : fieldSections ρ f (onComponent E S W i) U.val) :
      ∃ y, B.line.rep W y = wedge (B.fields.rep W (l z)) g.n :=
    (B.line.range_iff hW _).mpr (Places.fits_tangent hg
      ((B.fields.range_iff hW _).mp ⟨l z,rfl⟩))
  choose m hm using lift
  let d : fieldSections ρ f (onComponent E S W i) U.val →ₗ[K]
      fieldSections ρ f (twisted E L W) U.val :=
    { toFun := m
      map_add' := by
        intro z w
        apply B.line.inj W
        rw [hm,map_add,map_add,map_add,hm,hm]
        simp only [wedge,Prod.fst_add,Prod.snd_add]
        ring
      map_smul' := by
        intro c z
        apply B.line.inj W
        change B.line.rep W (m (c • z)) = B.line.rep W (c • m z)
        rw [hm,map_smul,map_smul,map_smul,hm]
        have hs (v : H × H) : wedge (c • v) g.n = c • wedge v g.n := by
          change (c • v.1) * g.n.2 - (c • v.2) * g.n.1 = c • (v.1*g.n.2 - v.2*g.n.1)
          simp only [Algebra.smul_def]
          ring
        exact hs _ }
  refine ⟨⟨(projectBranch ρ f E L W i U.val).comp d,?_⟩⟩
  intro x y
  let z := projectBranch ρ f E S W i U.val x
  change projectBranch ρ f E L W i U.val (m z) = projectBranch ρ f E L W i U.val y ↔ _
  rw [B.line_eq hW,hm]
  apply forall_congr'
  intro hi
  have ha := (e hi).wedge_left (hg (.inl ⟨i,hi⟩))
    ((Rows.fields_test _ _ _).mp (B.fields.at_meeting hW (l z) i hi))
  have hb := ((B.fields_eq hW i (l z) x).mp (hl z) hi).1
  exact Chart.vanishes_change (Chart.vanishes_chain ha hb)

namespace Tangent

variable {B} (q : B.Tangent W i)

theorem unique (q' : B.Tangent W i) : q.map = q'.map := by
  apply LinearMap.ext
  intro z
  obtain ⟨x,rfl⟩ := projectBranch_onto ρ f E S W i U z
  obtain ⟨y,hy⟩ := projectBranch_onto ρ f E L W i U (q.map (projectBranch ρ f E S W i U.val x))
  exact hy.symm.trans ((q'.graph x y).mpr ((q.graph x y).mp hy.symm)).symm

theorem natural {U' : X.affineOpens} {B' : FramedOpen ρ f E O S L atlas U'}
    {h : U'.val ≤ U.val} (e : CompatibleFrames h B B') (q' : B'.Tangent W i)
    (z : fieldSections ρ f (onComponent E S W i) U.val) :
    restrict ρ f (onComponent E L W i) h (q.map z) =
      q'.map (restrict ρ f (onComponent E S W i) h z) := by
  obtain ⟨x,rfl⟩ := projectBranch_onto ρ f E S W i U z
  obtain ⟨y,hy⟩ := projectBranch_onto ρ f E L W i U (q.map (projectBranch ρ f E S W i U.val x))
  symm
  rw [← hy,← restrict_branch,← restrict_branch,q'.graph]
  intro hi
  rw [e.fields.twist,e.line.twist]
  exact (q.graph x y).mp hy.symm
    (meets_of_le (B := B.ringData) (B' := B'.ringData) h i hi)

theorem surjective (hW : 0 ≤ W) (a : B.ringData.places.HasPair i) :
    Function.Surjective q.map := by
  obtain ⟨g,hg,e⟩ := a
  intro z
  obtain ⟨y,rfl⟩ := projectBranch_onto ρ f E L W i U z
  obtain ⟨x,hx⟩ := (B.fields.range_iff hW _).mpr
    (Places.fits_lift_line hg ((B.line.range_iff hW _).mp ⟨y,rfl⟩))
  refine ⟨projectBranch ρ f E S W i U.val x,(q.graph x y).mpr ?_⟩
  intro hi
  rw [hx]
  exact (e hi).lift_line (hg (.inl ⟨i,hi⟩))
    ((Rows.line_test _ _ _).mp (B.line.at_meeting hW y i hi))

theorem zero_iff (x : fieldSections ρ f (twisted E S W) U.val) :
    q.map (projectBranch ρ f E S W i U.val x) = 0 ↔
      (B.ringData.places.meets i → (atlas.branch i).chart.vanishes
        ((atlas.branch i).chart.left (W i) (B.fields.rep W x))) := by
  simpa only [map_zero,Chart.scalar,mul_zero,sub_zero] using q.graph x 0

theorem kernel (j : B.Inclusion W i) (hW : 0 ≤ W) (a : B.ringData.places.HasPair i)
    (z : fieldSections ρ f (onComponent E S W i) U.val) :
    q.map z = 0 ↔ ∃ y, j.map y = z := by
  obtain ⟨g,hg,e⟩ := a
  obtain ⟨x,rfl⟩ := projectBranch_onto ρ f E S W i U z
  rw [q.zero_iff]
  constructor
  · intro h
    obtain ⟨y,hy⟩ := (B.functions.range_iff hW _).mpr
      (Places.fits_kernel_value hg ((B.fields.range_iff hW _).mp ⟨x,rfl⟩))
    refine ⟨projectBranch ρ f E O W i U.val y,((j.graph x y).mpr ?_).symm⟩
    intro hi
    rw [hy]
    exact ⟨h hi,Chart.vanishes_flip ((e hi).second_diff (hg (.inl ⟨i,hi⟩))
      ((Rows.fields_test _ _ _).mp (B.fields.at_meeting hW x i hi)) (h hi))⟩
  · rintro ⟨y,h⟩ hi
    obtain ⟨w,rfl⟩ := projectBranch_onto ρ f E O W i U y
    exact ((j.graph x w).mp h.symm hi).1

theorem exact_at (j : B.Inclusion W i) (hW : 0 ≤ W) (a : B.ringData.places.HasPair i) :
    ExactAt j.map q.map := by
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  exact (q.kernel j hW a z).symm

end Tangent
end FramedOpen
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.tangent_exists
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Tangent.unique
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Tangent.natural
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Tangent.surjective
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Tangent.exact_at
