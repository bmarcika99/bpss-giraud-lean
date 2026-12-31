import QHD.Log.ChainReading
import QHD.StacksBridge.CoreEvaluation

/-! # The two sections of a bivalent component

Both end terms are degree zero on the projective line. The one-dimensional
normal section injects and the tangent section lifts because H¹ of the
normal summand vanishes. No splitting of the extension is used. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {A K : Type u} [CommRing A] [Field K]
  {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L : X.Modules}
  {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {M : Intersection ι}

theorem chain_dimension
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (i : ι) (hi : M.valency i = 2) :
    Module.finrank K (CoreSpace ρ f E S i) = 2 := by
  letI fo := (components_finite_of_p1 ρ f E o 0 i le_rfl).1
  letI fo₁ := (components_finite_of_p1 ρ f E o 0 i le_rfl).2
  letI fl := (components_finite_of_p1 ρ f E l 0 i le_rfl).1
  letI fs := (core_dimension o l t i).1
  obtain ⟨ho,hu⟩ := dimensions_of_p1 ρ f E o (B := 0) le_rfl i
  have hl := (dimensions_of_p1 ρ f E l (B := 0) le_rfl i).1
  simp [logDegree,irow,hi,hDim] at ho hu hl
  have hz : Module.finrank K (fieldH ρ f 1 (onComponent E O 0 i)) = 0 := by
    omega
  have hv : Subsingleton (fieldH ρ f 1 (onComponent E O 0 i)) :=
    Module.finrank_zero_iff.mp hz
  let n := t 0 i le_rfl
  let C := ShortComplex.mk n.normal n.tangent n.zero
  have he : C.ShortExact := n.exactness
  have ht : ExactAt (fieldMap ρ f 0 n.normal) (fieldMap ρ f 0 n.tangent) :=
    field_exact ρ f C he 0
  have hn : Function.Injective (fieldMap ρ f 0 n.normal) :=
    cycle_cohomology_h0_injective f C he
  have hs : Function.Surjective (fieldMap ρ f 0 n.tangent) :=
    field_surjective ρ f C he 0 hv
  have h := exactAt_rank_add ht
  rw [range_dim_of_injective _ hn, range_dim_of_surjective _ hs] at h
  unfold CoreSpace
  omega

theorem chain_glue_of_reading [Infinite K]
    (o : ProjectiveLineRestrictions ρ f E M O 0)
    (l : ProjectiveLineRestrictions ρ f E M L (logDegree M))
    (t : ComponentSequences E O S L) (i : ι) (hi : M.valency i = 2)
    {d : ℕ} {u v : CoreSpace ρ f E S i →ₗ[K] K × K}
    (a : QHD.Log.ChainReading d u v) : QHD.Log.ChainGlue d u v := by
  letI := (core_dimension o l t i).1
  exact a.glue (chain_dimension o l t i hi)

end QHD.StacksBridge

#print axioms QHD.StacksBridge.chain_dimension
#print axioms QHD.StacksBridge.chain_glue_of_reading
