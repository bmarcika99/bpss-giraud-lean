import QHD.StacksBridge.NormalOnQuotient
import QHD.StacksBridge.GlobalRationalSections

/-! # Descent of the normal inclusion

The three untwisted pairs need not restrict to each other. Their maps
on every component quotient commute by the residue characterization. -/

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

theorem Cover.linear_descend (C : Cover X) {Z : Type u} [AddCommGroup Z] [Module K Z]
    (l : Z →ₗ[K] fieldSections ρ f F C.U) (r : Z →ₗ[K] fieldSections ρ f F C.V)
    (e : ∀ z, restrict ρ f F C.l (l z) = restrict ρ f F C.r (r z)) :
    ∃ j : Z →ₗ[K] fieldH ρ f 0 F,
      (∀ z, atOpen ρ f F C.U (j z) = l z) ∧ (∀ z, atOpen ρ f F C.V (j z) = r z) := by
  choose g a b using fun z => C.descend (ρ := ρ) (f := f) (F := F) (l z) (r z) (e z)
  refine ⟨{ toFun := g
            map_add' := ?_
            map_smul' := ?_ },a,b⟩
  · intro x y
    apply C.joint <;> simp only [map_add,a,b]
  · intro c x
    change g (c • x) = c • g x
    apply C.joint <;> simp only [map_smul,a,b]

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

/-- A finite family of untwisted pairs. There is no condition on
a normal map in positive degree. -/
structure Pairs : Prop where
  left : ∀ i, C.left.ringData.places.HasPair i
  right : ∀ i, C.right.ringData.places.HasPair i
  overlap : ∀ i, C.overlap.ringData.places.HasPair i

structure NormalH0 (W : ICycle ι) (i : ι) where
  map : fieldH ρ f 0 (onComponent E O W i) →ₗ[K] fieldH ρ f 0 (onComponent E S W i)
  left : C.left.Inclusion W i
  right : C.right.Inclusion W i
  onLeft : ∀ z, atOpen ρ f _ C.opens.U (map z) =
    left.map (atOpen ρ f _ C.opens.U z)
  onRight : ∀ z, atOpen ρ f _ C.opens.V (map z) =
    right.map (atOpen ρ f _ C.opens.V z)

variable {C} [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem BranchData.toPairs {Y : ι → EmbeddedLine ρ f} {M : Intersection ι}
    (b : C.BranchData Y t) (l : ComponentTwists Y E M L (logDegree M)) :
    C.Pairs := ⟨b.left.pairs l,b.right.pairs l,b.intersection l⟩

theorem Pairs.layers (p : C.Pairs) (hW : 0 ≤ W) : C.LayerCharts hW where
  pair D j hD := by
    unfold RationalPair.source
    refine Representation.coordinates (i := j) _ _ _ ?_ hD
    intro b
    cases b
    · exact p.right j
    · exact p.left j
  overlapCoordinates D j hD := by
    unfold RationalPair.target
    refine Representation.coordinates (i := j) _ _ _ ?_ hD
    intro _
    exact p.overlap j

theorem Pairs.normal (p : C.Pairs) (hW : 0 ≤ W) (i : ι) :
    Nonempty (C.NormalH0 W i) := by
  obtain ⟨l⟩ := C.left.inclusion_exists hW (p.left i)
  obtain ⟨r⟩ := C.right.inclusion_exists hW (p.right i)
  obtain ⟨o⟩ := C.overlap.inclusion_exists hW (p.overlap i)
  let Y := onComponent E O W i
  let T := onComponent E S W i
  let a := l.map.comp (atOpen ρ f Y C.opens.U)
  let b := r.map.comp (atOpen ρ f Y C.opens.V)
  have he (z : fieldH ρ f 0 Y) :
      restrict ρ f T C.opens.l (a z) = restrict ρ f T C.opens.r (b z) := by
    change restrict ρ f T C.opens.l (l.map (atOpen ρ f Y C.opens.U z)) =
      restrict ρ f T C.opens.r (r.map (atOpen ρ f Y C.opens.V z))
    rw [l.natural C.left_res o,r.natural C.right_res o,atOpen_res,atOpen_res]
  obtain ⟨j,hj,hk⟩ := C.opens.linear_descend (F := T) a b he
  exact ⟨⟨j,l,r,hj,hk⟩⟩

theorem NormalH0.injective (j : C.NormalH0 W i) (hW : 0 ≤ W) : Function.Injective j.map := by
  intro x y he
  apply C.opens.joint
  · apply j.left.injective hW
    rw [← j.onLeft,← j.onLeft,he]
  · apply j.right.injective hW
    rw [← j.onRight,← j.onRight,he]

theorem NormalH0.unique (j k : C.NormalH0 W i) : j.map = k.map := by
  apply LinearMap.ext
  intro y
  apply C.opens.joint
  · rw [j.onLeft,k.onLeft,j.left.unique k.left]
  · rw [j.onRight,k.onRight,j.right.unique k.right]

end RationalPair

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Cover.linear_descend
#print axioms QHD.StacksBridge.OpenCech.RationalPair.BranchData.toPairs
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.normal
#print axioms QHD.StacksBridge.OpenCech.RationalPair.NormalH0.injective
#print axioms QHD.StacksBridge.OpenCech.RationalPair.NormalH0.unique
