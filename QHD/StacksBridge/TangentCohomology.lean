import QHD.StacksBridge.NormalBundle
import QHD.StacksBridge.ResolutionCycles
import QHD.Geometry.TangentDimensions

/-! # Tangent cohomology from the normal restriction sequence

The correction term depends on the normal line degrees, finiteness of
logarithmic H^1, and vanishing of H^2 on a resolution. It does not depend
on a logarithmic connection or on the characteristic of the field.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {C : ι → EmbeddedLine ρ f} {S T N : X.Modules}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [S.IsCoherent]

/-- The actual normal sequence gives finiteness of tangent H^1 and the
normal bundle correction, in arbitrary characteristic. -/
theorem TangentRestriction.cohomology_of_finite (r : ExceptionalFamily f E)
    (D : TangentRestriction C M S T N) (hd : ∀ i, M.entry i i ≤ -2)
    [FiniteDimensional K (fieldH ρ f 1 S)] :
    FiniteDimensional K (fieldH ρ f 1 T) ∧
      (hDim ρ f 1 T : ℤ) = hDim ρ f 1 S + ∑ i, (-M.entry i i - 1) := by
  letI : S.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent S
  obtain ⟨h₀,h₁,hn⟩ := D.normal_dimensions hd
  letI : FiniteDimensional K (fieldH ρ f 1 N) := h₁
  let C₀ := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C₀.ShortExact := D.seq.exactness
  have hs : Function.Surjective (fieldMap ρ f 1 D.seq.tangent) :=
    cycle_cohomology_surjective_of_isZero f C₀ he 1
      (isZero_cohomology_two_le_of_projective f r.proj r.closed S 2 le_rfl)
  have h := tangent_dimension (fieldDelta ρ f C₀ he) (fieldMap ρ f 1 D.seq.normal)
    (fieldMap ρ f 1 D.seq.tangent) h₀ (field_exact_right ρ f C₀ he)
    (field_exact ρ f C₀ he 1) hs
  refine ⟨finite_middle (field_exact ρ f C₀ he 1), ?_⟩
  rw [← hn]
  unfold hDim
  exact_mod_cast h

end QHD.StacksBridge
