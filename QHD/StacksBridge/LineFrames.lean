import QHD.StacksBridge.ScalarChart
import QHD.StacksBridge.DifferentialFrames

/-! # Elimination of the two line frames and the common value

Fix a single pairing on the entire resolution. Choose matrices
independently on the two affines and their intersection. The test on
exact wedges makes both comparisons hold for this same choice.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {L : X.Modules} {U W : X.affineOpens} {V : Cover X}
    {H : Type w} [Field H] [Algebra K H]
    {d : PowerData K H M} {B : ParameterAtlas d}
    [IsProper f]

structure ScalarCover (D : TangentCharts Y E M V) (B : ParameterAtlas d) where
  left : ScalarChart ρ f E B ⟨V.U,V.affineU⟩
  right : ScalarChart ρ f E B ⟨V.V,V.affineV⟩
  overlap : AffineRingData E B.atlas ⟨V.over,V.affine_intersection f⟩
  left_res : ∀ s, overlap.j (X.presheaf.map (homOfLE V.l).op s) = left.ringData.j s
  right_res : ∀ s, overlap.j (X.presheaf.map (homOfLE V.r).op s) = right.ringData.j s
  other : overlap.places.other ⊆ left.ringData.places.other ∨
    overlap.places.other ⊆ right.ringData.places.other
  ordinary : B.atlas.ordinary ⊆ left.ringData.places.other ∪ right.ringData.places.other

namespace ScalarCover

variable {D : TangentCharts Y E M V}

def forget (R : ScalarFrames D L B) : ScalarCover D B where
  left := ScalarChart.ofOpen R.left R.left_local
  right := ScalarChart.ofOpen R.right R.right_local
  overlap := R.overlap
  left_res := R.left_res
  right_res := R.right_res
  other := R.other
  ordinary := R.ordinary

theorem intersection (R : ScalarCover D B) :
    ∃ Z : ScalarChart ρ f E B ⟨V.over,V.affine_intersection f⟩, Z.ringData = R.overlap := by
  rcases R.other with h|h
  · exact ⟨R.left.restrict R.overlap V.l R.left_res h,rfl⟩
  · exact ⟨R.right.restrict R.overlap V.r R.right_res h,rfl⟩

variable [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver ρ f).relativeDifferentials 2]

theorem realize [NeZero (2 : K)] (R : ScalarCover D B) (inv : InvertibleLine (canonicalTwo (resolutionOver ρ f))) :
    Nonempty (ScalarFrames D (D.divisors.logLine inv) B) := by
  obtain ⟨ev⟩ := Reduced.pairing D.divisors inv
  obtain ⟨c,hc⟩ := R.left.exists_frame inv ev D.onU
  obtain ⟨b,hb⟩ := R.right.exists_frame inv ev D.onV
  obtain ⟨Z,hZ⟩ := R.intersection
  let G : ∀ i, ComponentEquation E i ⟨V.over,V.affine_intersection f⟩ :=
    fun i => (D.onU i).restrictTo (V := ⟨V.over,V.affine_intersection f⟩) V.l
  obtain ⟨m,hm⟩ := Z.exists_frame inv ev G
  have l : ∀ s, Z.ringData.j (X.presheaf.map (homOfLE V.l).op s) = R.left.ringData.j s := by
    rw [hZ]
    exact R.left_res
  have r : ∀ s, Z.ringData.j (X.presheaf.map (homOfLE V.r).op s) = R.right.ringData.j s := by
    rw [hZ]
    exact R.right_res
  have lc := R.left.compatible inv ev Z V.l l hc hm
  have rc := R.right.compatible inv ev Z V.r r hb hm
  have value : CommonLineValue R.overlap V.l V.r c b := by
    rw [← hZ]
    exact CommonLineValue.of_compatible lc rc
  exact ⟨{
    left := ⟨R.left.ringData,c⟩
    right := ⟨R.right.ringData,b⟩
    overlap := R.overlap
    left_res := R.left_res
    right_res := R.right_res
    value := value
    left_local := ⟨R.left.exceptional,R.left.ordinary⟩
    right_local := ⟨R.right.exceptional,R.right.ordinary⟩
    other := R.other
    ordinary := R.ordinary }⟩

theorem frames_iff [NeZero (2 : K)] (D : TangentCharts Y E M V) (B : ParameterAtlas d)
    (inv : InvertibleLine (canonicalTwo (resolutionOver ρ f))) :
    Nonempty (ScalarFrames D (D.divisors.logLine inv) B) ↔ Nonempty (ScalarCover D B) := by
  constructor
  · rintro ⟨R⟩
    exact ⟨forget R⟩
  · rintro ⟨R⟩
    exact R.realize inv

end ScalarCover
end QHD.StacksBridge.OpenCech
