import QHD.Log.ConormalSplit
import QHD.Log.CotangentCoordinates
import QHD.Log.DivisorialSections
import QHD.StacksBridge.LogResolution

/-!
# The unit and the nonzero-residue step on a resolution

One function field, one rational basis of differentials and one
power trivialization serve every effective twist. The actual normal
inclusion and restrictions on H⁰ are the maps of the resolution.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {A K : Type u} [CommRing A] [Field K]
  [Algebra ℚ K] {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}

structure DivisorialModel (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (M : Intersection ι) (t : ComponentSequences E O S L)
    (F : Type w) [Field F] [Algebra K F] where
  z : RCycle ι
  adjunction : M.IsAnticanonical z
  coordinates : QHD.Log.Coordinates K F
  n : ℕ
  hn : (n : F) ≠ 0
  value : F
  nonzero : value ≠ 0
  atlas : QHD.Log.Atlas (coordinates.plane n hn value nonzero) (logClass z)
  sections : ∀ B : ICycle ι, 0 ≤ B → QHD.Log.Sections atlas B
    (fieldH ρ f 0 (twisted E S B)) (fieldH ρ f 0 (twisted E O B))
  reduce : ∀ B i (hB : 0 ≤ B), QHD.Log.Reduction (sections B hB) i
    (restriction ρ f E S B (basisCycle i)) (restriction ρ f E O B (basisCycle i))
    (fieldMap ρ f 0 (t B i hB).normal)

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}
    {t : ComponentSequences E O S L} {F : Type w} [Field F] [Algebra K F]

theorem DivisorialModel.units (D : DivisorialModel ρ f M t F) :
    UnitSection ρ f E O := by
  obtain ⟨w,hw⟩ := (D.sections 0 le_rfl).unit
  exact fun i => ⟨w,(D.reduce 0 i le_rfl).unit_ne w hw⟩

/-- At a permitted step the normal inclusion on H⁰ is invertible. -/
theorem normal_bijective_of_permitted
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) {z : RCycle ι} (hz : M.IsAnticanonical z)
    {B : ICycle ι} {i : ι} (hB : 0 ≤ B) (hp : M.Permitted (logClass z) B i) :
    Function.Bijective (fieldMap ρ f 0 (t B i hB).normal) := by
  let N := t B i hB
  let C := ShortComplex.mk N.normal N.tangent N.zero
  have he : C.ShortExact := N.exactness
  refine ⟨cycle_cohomology_h0_injective f C he,?_⟩
  have hdeg : ∀ j, M.row (logClass z) j = (logDegree M j : ℚ) := by
    intro j
    rw [M.logClass_row hz]
    simp [logDegree]
  have hn := CycleCohomologyData.permitted_negative_degree (M := M) (deg := logDegree M)
    (logClass z) B i hdeg hp
  have hdim := (dimensions_of_p1 ρ f E det hB i).1
  letI hL := (components_finite_of_p1 ρ f E det B i hB).1
  have hv : Subsingleton (fieldH ρ f 0 (onComponent E L B i)) := by
    have h₀ : Module.finrank K (fieldH ρ f 0 (onComponent E L B i)) = 0 := by
      unfold hDim at hdim
      omega
    exact Module.finrank_zero_iff.mp h₀
  intro y
  have ex : LinearMap.range (fieldMap ρ f 0 N.normal) =
      LinearMap.ker (fieldMap ρ f 0 N.tangent) := field_exact ρ f C he 0
  refine LinearMap.mem_range.mp (show y ∈ LinearMap.range (fieldMap ρ f 0 N.normal) from ?_)
  rw [ex,LinearMap.mem_ker]
  exact hv.elim _ _

theorem DivisorialModel.squares (D : DivisorialModel ρ f M t F)
    (det : ProjectiveLineRestrictions ρ f E M L (logDegree M)) :
    ResidueSquares ρ f E M O S L t := by
  intro z hz B i _ hp _ hB
  have he : z = D.z := M.anticanonical_unique hz D.adjunction
  subst z
  exact (D.reduce B i hB).square (normal_bijective_of_permitted det t D.adjunction hB hp)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.DivisorialModel.units
#print axioms QHD.StacksBridge.normal_bijective_of_permitted
#print axioms QHD.StacksBridge.DivisorialModel.squares
