import QHD.StacksBridge.NormalDescent
import QHD.StacksBridge.TangentProjection

/-! # Exactness on the actual H⁰ of the three component restrictions

The tangent arrows glue by their coefficient characterization. Normal
preimages agree on the overlap by injectivity. This proves left exactness
on H⁰ without assuming any normal sequence of sheaves. -/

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

namespace RationalPair

variable (C : RationalPair ρ f E O S L atlas)

structure TangentH0 (W : ICycle ι) (i : ι) where
  map : fieldH ρ f 0 (onComponent E S W i) →ₗ[K] fieldH ρ f 0 (onComponent E L W i)
  left : C.left.Tangent W i
  right : C.right.Tangent W i
  onLeft : ∀ z, atOpen ρ f _ C.opens.U (map z) =
    left.map (atOpen ρ f _ C.opens.U z)
  onRight : ∀ z, atOpen ρ f _ C.opens.V (map z) =
    right.map (atOpen ρ f _ C.opens.V z)

variable {C} [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem Pairs.tangent (p : C.Pairs) (hW : 0 ≤ W) (i : ι) :
    Nonempty (C.TangentH0 W i) := by
  obtain ⟨l⟩ := C.left.tangent_exists hW (p.left i)
  obtain ⟨r⟩ := C.right.tangent_exists hW (p.right i)
  obtain ⟨o⟩ := C.overlap.tangent_exists hW (p.overlap i)
  let Y := onComponent E S W i
  let T := onComponent E L W i
  let a := l.map.comp (atOpen ρ f Y C.opens.U)
  let b := r.map.comp (atOpen ρ f Y C.opens.V)
  have he (z : fieldH ρ f 0 Y) :
      restrict ρ f T C.opens.l (a z) = restrict ρ f T C.opens.r (b z) := by
    change restrict ρ f T C.opens.l (l.map (atOpen ρ f Y C.opens.U z)) =
      restrict ρ f T C.opens.r (r.map (atOpen ρ f Y C.opens.V z))
    rw [l.natural C.left_res o,r.natural C.right_res o,atOpen_res,atOpen_res]
  obtain ⟨j,hj,hk⟩ := C.opens.linear_descend (F := T) a b he
  exact ⟨⟨j,l,r,hj,hk⟩⟩

theorem TangentH0.unique (q q' : C.TangentH0 W i) : q.map = q'.map := by
  apply LinearMap.ext
  intro x
  apply C.opens.joint
  · rw [q.onLeft,q'.onLeft,q.left.unique q'.left]
  · rw [q.onRight,q'.onRight,q.right.unique q'.right]

theorem Pairs.kernel (p : C.Pairs) (hW : 0 ≤ W) (j : C.NormalH0 W i)
    (q : C.TangentH0 W i) (x : fieldH ρ f 0 (onComponent E S W i)) :
    q.map x = 0 ↔ ∃ z, j.map z = x := by
  let T := onComponent E S W i
  let Y := onComponent E O W i
  have a := q.left.kernel j.left hW (p.left i) (atOpen ρ f T C.opens.U x)
  have b := q.right.kernel j.right hW (p.right i) (atOpen ρ f T C.opens.V x)
  constructor
  · intro hx
    obtain ⟨u,hu⟩ := a.mp (by rw [← q.onLeft,hx,map_zero])
    obtain ⟨v,hv⟩ := b.mp (by rw [← q.onRight,hx,map_zero])
    obtain ⟨o⟩ := C.overlap.inclusion_exists hW (p.overlap i)
    have he : restrict ρ f Y C.opens.l u = restrict ρ f Y C.opens.r v := by
      apply o.injective hW
      rw [← j.left.natural C.left_res o,← j.right.natural C.right_res o,
        hu,hv,atOpen_res,atOpen_res]
    obtain ⟨z,hz,hz'⟩ := C.opens.descend (ρ := ρ) (f := f) (F := Y) u v he
    refine ⟨z,?_⟩
    apply C.opens.joint
    · rw [j.onLeft,hz]
      exact hu
    · rw [j.onRight,hz']
      exact hv
  · rintro ⟨z,hz⟩
    apply C.opens.joint
    · rw [q.onLeft,map_zero]
      exact a.mpr ⟨atOpen ρ f Y C.opens.U z,by rw [← j.onLeft,hz]⟩
    · rw [q.onRight,map_zero]
      exact b.mpr ⟨atOpen ρ f Y C.opens.V z,by rw [← j.onRight,hz]⟩

theorem Pairs.exact_at (p : C.Pairs) (hW : 0 ≤ W) (j : C.NormalH0 W i)
    (q : C.TangentH0 W i) : ExactAt j.map q.map := by
  apply Submodule.ext
  intro z
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  exact (p.kernel hW j q z).symm

/-- Negative degree of the tangent quotient makes the constructed
inclusion an isomorphism on H⁰ at a permitted step. -/
theorem Pairs.bijective {M : Intersection ι} {z : RCycle ι}
    (p : C.Pairs) (hW : 0 ≤ W) (j : C.NormalH0 W i)
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (hz : M.IsAnticanonical z) (hp : M.Permitted (Intersection.logClass z) W i) :
    Function.Bijective j.map := by
  have hdeg : ∀ k, M.row (Intersection.logClass z) k = (logDegree M k : ℚ) := by
    intro k
    rw [M.logClass_row hz]
    simp [logDegree]
  have hn := CycleCohomologyData.permitted_negative_degree (M := M) (deg := logDegree M)
    (Intersection.logClass z) W i hdeg hp
  have hdim := (dimensions_of_p1 ρ f E det hW i).1
  letI fl := (components_finite_of_p1 ρ f E det W i hW).1
  have hzero : Module.finrank K (fieldH ρ f 0 (onComponent E L W i)) = 0 := by
    unfold hDim at hdim
    omega
  have hv : Subsingleton (fieldH ρ f 0 (onComponent E L W i)) :=
    Module.finrank_zero_iff.mp hzero
  obtain ⟨q⟩ := p.tangent hW i
  exact ⟨j.injective hW,fun x => (p.kernel hW j q x).mp (hv.elim _ _)⟩

end RationalPair
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.tangent
#print axioms QHD.StacksBridge.OpenCech.RationalPair.TangentH0.unique
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.exact_at
#print axioms QHD.StacksBridge.OpenCech.RationalPair.Pairs.bijective
