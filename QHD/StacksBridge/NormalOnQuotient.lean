import QHD.StacksBridge.NormalMultiplication
import QHD.StacksBridge.AffineResidueTests

/-! # The normal inclusion on an affine component

Use the graph of the map to characterize it intrinsically. This proves
independence of the lift, of the section splitting, and of the choice of
untwisted normal generator. The same description proves naturality. -/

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

/-- All representatives, including those on opens disjoint from Eᵢ. -/
structure Inclusion (W : ICycle ι) (i : ι) where
  map : fieldSections ρ f (onComponent E O W i) U.val →ₗ[K]
    fieldSections ρ f (onComponent E S W i) U.val
  graph : ∀ x z, projectBranch ρ f E S W i U.val x =
    map (projectBranch ρ f E O W i U.val z) ↔ B.NormalResidue W i x z

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem inclusion_exists (hW : 0 ≤ W)
    (a : B.ringData.places.HasPair i) : Nonempty (B.Inclusion W i) := by
  obtain ⟨m,hm⟩ := B.multiply_normal hW a
  obtain ⟨l,hl⟩ := branch_split ρ f E O W i U
  refine ⟨⟨(projectBranch ρ f E S W i U.val).comp (m.comp l),?_⟩⟩
  intro x z
  let w := l (projectBranch ρ f E O W i U.val z)
  have hw : projectBranch ρ f E O W i U.val w = projectBranch ρ f E O W i U.val z := hl _
  change projectBranch ρ f E S W i U.val x = projectBranch ρ f E S W i U.val (m w) ↔ _
  rw [B.fields_eq hW]
  constructor
  · intro h hi
    obtain ⟨p,q⟩ := h hi
    obtain ⟨u,v⟩ := hm w hi
    exact ⟨by simpa only [sub_add_cancel] using p.add u,
      Chart.vanishes_chain (Chart.vanishes_chain q v) ((B.function_eq hW i w z).mp hw hi)⟩
  · intro h hi
    obtain ⟨p,q⟩ := h hi
    obtain ⟨u,v⟩ := hm w hi
    exact ⟨p.sub u,Chart.vanishes_chain q (Chart.vanishes_flip
      (Chart.vanishes_chain v ((B.function_eq hW i w z).mp hw hi)))⟩

namespace Inclusion

variable {B} (j : B.Inclusion W i)

theorem injective (hW : 0 ≤ W) : Function.Injective j.map := by
  have hz : ∀ y, j.map y = 0 → y = 0 := by
    intro y he
    obtain ⟨z,rfl⟩ := projectBranch_onto ρ f E O W i U y
    have h := (j.graph 0 z).mp ((map_zero (projectBranch ρ f E S W i U.val)).trans he.symm)
    rw [← map_zero (projectBranch ρ f E O W i U.val),B.function_eq hW]
    intro hi
    have hv := Chart.vanishes_flip (h hi).2
    simpa only [map_zero,Chart.top,Chart.right,Chart.coeff,Prod.fst_zero,Prod.snd_zero,
      mul_zero,add_zero] using hv
  intro x y he
  exact sub_eq_zero.mp (hz (x-y) (by rw [map_sub,he,sub_self]))

theorem unique (j' : B.Inclusion W i) : j.map = j'.map := by
  apply LinearMap.ext
  intro y
  obtain ⟨z,rfl⟩ := projectBranch_onto ρ f E O W i U y
  obtain ⟨x,hx⟩ := projectBranch_onto ρ f E S W i U (j.map (projectBranch ρ f E O W i U.val z))
  exact hx.symm.trans ((j'.graph x z).mpr ((j.graph x z).mp hx))

theorem natural {U' : X.affineOpens} {B' : FramedOpen ρ f E O S L atlas U'}
    {h : U'.val ≤ U.val} (e : CompatibleFrames h B B') (j' : B'.Inclusion W i)
    (y : fieldSections ρ f (onComponent E O W i) U.val) :
    restrict ρ f (onComponent E S W i) h (j.map y) =
      j'.map (restrict ρ f (onComponent E O W i) h y) := by
  obtain ⟨z,rfl⟩ := projectBranch_onto ρ f E O W i U y
  obtain ⟨x,hx⟩ := projectBranch_onto ρ f E S W i U (j.map (projectBranch ρ f E O W i U.val z))
  rw [← hx,← restrict_branch,← restrict_branch,j'.graph]
  intro hi
  rw [e.fields.twist,e.functions.twist]
  exact (j.graph x z).mp hx
    (meets_of_le (B := B.ringData) (B' := B'.ringData) h i hi)

/-- The formula on products holds for every admissible multiplier
by uniqueness of the component class. -/
theorem on_product {n : H × H}
    (hl : (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left 0 n))
    (hr : (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right 0 n - 1))
    (hW : 0 ≤ W) (x : fieldSections ρ f (twisted E S W) U.val)
    (z : fieldSections ρ f (twisted E O W) U.val)
    (he : B.fields.rep W x = B.functions.rep W z • n) :
    projectBranch ρ f E S W i U.val x = j.map (projectBranch ρ f E O W i U.val z) := by
  rw [j.graph]
  intro hi
  rw [he]
  exact Chart.scaled_residue (atlas.det i)
    ((Rows.volume_test _ _ _).mp (B.functions.at_meeting hW z i hi)) hl hr

end Inclusion
end FramedOpen

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.inclusion_exists
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Inclusion.injective
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Inclusion.natural
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.Inclusion.on_product
