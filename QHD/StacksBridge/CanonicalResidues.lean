import QHD.StacksBridge.LogRestrictionData
import QHD.StacksBridge.ComponentExactH0

/-! # Reduction using the canonical twisted normal inclusion

Only one meeting affine is needed to read the coefficient. At a permitted
step the tangent target has no global sections. Exactness for the
constructed arrows then gives the isomorphism in the residue square. -/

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
    {i : ι}

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

def readTop (W : ICycle ι) (i : ι) :
    fieldSections ρ f (twisted E O W) U.val →ₗ[K] H where
  toFun z := (atlas.branch i).chart.top (W i) (B.functions.rep W z)
  map_add' x y := by simp only [map_add,Chart.top,mul_add]
  map_smul' c x := by
    simp only [map_smul,RingHom.id_apply,Algebra.smul_def,Chart.top]
    ring

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem canonical_reduction (hW : 0 ≤ W) (hi : B.ringData.places.meets i)
    (j : B.Inclusion W i)
    (J : fieldH ρ f 0 (onComponent E O W i) →ₗ[K] fieldH ρ f 0 (onComponent E S W i))
    (localJ : ∀ y, atOpen ρ f _ U.val (J y) = j.map (atOpen ρ f _ U.val y))
    (detect : Function.Injective (atOpen ρ f (onComponent E O W i) U.val))
    (D : QHD.Log.Sections atlas W (fieldH ρ f 0 (twisted E S W))
      (fieldH ρ f 0 (twisted E O W)))
    (one : ∀ x, D.one x = B.fields.globalRep W x)
    (two : ∀ x, D.two x = B.functions.globalRep W x) :
    Nonempty (QHD.Log.Reduction D i (restriction ρ f E S W (basisCycle i))
      (restriction ρ f E O W (basisCycle i)) J) := by
  obtain ⟨l,hl⟩ := branch_split ρ f E O W i U
  let lift := l.comp (atOpen ρ f (onComponent E O W i) U.val)
  have he (y : fieldH ρ f 0 (onComponent E O W i)) :
      projectBranch ρ f E O W i U.val (lift y) = atOpen ρ f _ U.val y := hl _
  refine ⟨{ value := (B.readTop W i).comp lift
            normal := ?_
            top := ?_ }⟩
  · intro x y e
    have ep := congrArg (atOpen ρ f (onComponent E S W i) U.val) e
    rw [atOpen_branch,localJ,← he y] at ep
    rw [one]
    exact (j.graph (atOpen ρ f (twisted E S W) U.val x) (lift y)).mp ep.symm hi
  · intro x y
    rw [two]
    have h := B.function_eq hW i (atOpen ρ f (twisted E O W) U.val x) (lift y)
    rw [← atOpen_branch,he] at h
    exact ⟨fun e => detect (h.mpr (fun _ => e)),
      fun e => h.mp (congrArg (atOpen ρ f _ U.val) e) hi⟩

end FramedOpen

namespace RationalPair

variable {C : RationalPair ρ f E O S L atlas}
    [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem NormalH0.reduction (j : C.NormalH0 W i) (hW : 0 ≤ W)
    (v : ∀ k, C.Visible k) (o : C.Exhausts) :
    Nonempty (QHD.Log.Reduction (C.globalSections v o hW) i
      (restriction ρ f E S W (basisCycle i)) (restriction ρ f E O W (basisCycle i)) j.map) := by
  rcases (v i).cover with hi | hi
  · exact C.left.canonical_reduction hW hi j.left j.map j.onLeft (C.detect_left (v i) hW hi)
      (C.globalSections v o hW) (fun _ => rfl) (fun _ => rfl)
  · exact C.right.canonical_reduction hW hi j.right j.map j.onRight (C.detect_right (v i) hW hi)
      (C.globalSections v o hW) C.common_one C.common_two

theorem Pairs.units (p : C.Pairs) (v : ∀ k, C.Visible k) (o : C.Exhausts) :
    UnitSection ρ f E O := by
  obtain ⟨x,hx⟩ := (C.globalSections v o (W := 0) le_rfl).unit
  intro i
  obtain ⟨j⟩ := p.normal (W := 0) le_rfl i
  obtain ⟨D⟩ := j.reduction le_rfl v o
  exact ⟨x,D.unit_ne x hx⟩

end RationalPair

open QHD.Numerical.Intersection

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    {M : Intersection ι} {z : RCycle ι}
    {P' : Plane K H} {A' : Atlas P' (logClass z)}
    {C : RationalPair ρ f E O S L A'}

/-- Compare the two restriction images at a permitted step using the
actual coefficient-field residue. This works over every coefficient field. -/
theorem RationalPair.Pairs.image_of_weightScalar_ne_zero (p : C.Pairs)
    (v : ∀ k, C.Visible k) (o : C.Exhausts) (hz : M.IsAnticanonical z)
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (triv : ProjectiveLineRestrictions ρ f E M O 0)
    (t : ComponentSequences E O S L) {W : ICycle ι} {i : ι}
    (hW : 0 ≤ W) (hp : M.Permitted (logClass z) W i)
    (hn : A'.weightScalar W i ≠ 0) :
    (dimensions ρ f E S).im W (basisCycle i) ≤
      (dimensions ρ f E O).im W (basisCycle i) := by
  letI hO := (components_finite_of_p1 ρ f E triv W i hW).1
  letI hS := (components_finite_of_normal ρ f E (components_finite_of_p1 ρ f E triv)
    (components_finite_of_p1 ρ f E det) t W i hW).1
  obtain ⟨j⟩ := p.normal hW i
  have hj := p.bijective hW j det hz hp
  obtain ⟨D⟩ := j.reduction hW v o
  obtain ⟨d,r,comm,act⟩ := D.square_over hj
  exact Int.ofNat_le.mpr (residue_image_bound (restriction ρ f E S W (basisCycle i))
    (restriction ρ f E O W (basisCycle i)) j.map hj.2 d r _ hn comm act)

theorem RationalPair.Pairs.images [Algebra ℚ K] (p : C.Pairs) (v : ∀ k, C.Visible k) (o : C.Exhausts)
    (hz : M.IsAnticanonical z)
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (triv : ProjectiveLineRestrictions ρ f E M O 0)
    (t : ComponentSequences E O S L) :
    CycleDimensions.NonzeroImages M z (dimensions ρ f E S) (dimensions ρ f E O) := by
  intro W i h hp hn
  have hW := (inner_nonneg M).trans h
  apply p.image_of_weightScalar_ne_zero v o hz det triv t hW hp
  rw [A'.weightScalar_eq_cast_residue W i]
  intro he
  exact hn ((algebraMap ℚ K).injective (he.trans (map_zero _).symm))

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.NormalH0.reduction
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.units
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.images
