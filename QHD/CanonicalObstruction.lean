import QHD.CanonicalResolution

/-! # The obstruction with canonical normal maps and forest normalization

As in IntrinsicObstruction, the lifting quotient is the actual quotient
of derivations. The hypotheses on the smoothing and its compactification
remain explicit. This module replaces the resolution-side inputs. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

variable [CharZero K] [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

/-- The tangent dimension calculation of SmoothingObstruction only
needs finiteness of the component cohomology and the normal layers. -/
theorem canonical_tangent_h1 (r : ExceptionalFamily f E) (G : CanonicalGeometry ρ f E M O S L H)
    (D : TangentRestriction G.component M S T N) (hd : ∀ i, M.entry i i ≤ -2) :
    (hDim ρ f 1 T : ℤ) = hDim ρ f 1 S + ∑ i, (-M.entry i i - 1) := by
  obtain ⟨h₀,h₁,hn⟩ := D.normal_dimensions hd
  letI : S.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent S
  letI := unit_twist_iso S
  have ht := twisted_finite ρ f E S r (layers_finite_of_components ρ f E S G.finiteS)
    (B := 0) le_rfl
  unfold twisted at ht
  rw [integralCycleIdeal_zero] at ht
  letI : FiniteDimensional K (fieldH ρ f 1 S) :=
    Module.Finite.equiv (fieldEquiv ρ f 1 (asIso (cycleTwistι 1 S)))
  let C := ShortComplex.mk D.seq.normal D.seq.tangent D.seq.zero
  have he : C.ShortExact := D.seq.exactness
  have hs : Function.Surjective (fieldMap ρ f 1 D.seq.tangent) :=
    cycle_cohomology_surjective_of_isZero f C he 1
      (isZero_cohomology_two_le_of_projective f r.proj r.closed S 2 le_rfl)
  have h := tangent_dimension (fieldDelta ρ f C he) (fieldMap ρ f 1 D.seq.normal)
    (fieldMap ρ f 1 D.seq.tangent) h₀ (field_exact_right ρ f C he)
    (field_exact ρ f C he 1) hs
  rw [← hn]
  unfold hDim
  exact_mod_cast h

variable {B : Type u} [CommRing B] [Algebra K B] [Algebra K A]
    {π : B →ₐ[K] A} {t : B} {F : Type w} [Field F]
    {Y Z : SurfaceData K} {W : SurfaceData F} {e : ℤ}

theorem canonical_fibre_euler_gt_one (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : CanonicalGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) : 1 < e := by
  have hp := intrinsic_defect_positive P frame charts cmp
  have he := wahl_formula M (canonical_tangent_h1 r G D (abc_diagonal_bounds b R).1)
    (cmp.toGlobal b R G.rational)
  change (Module.finrank K (liftingQuotient π t) : ℤ) =
    (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum + 2 * (e-1) at he
  have h := G.bound r b R
  omega

theorem no_qhd_canonical (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : CanonicalGeometry (algebraMap K A) f E M O S L H)
    (D : TangentRestriction G.component M S T N) (P : SpecialFibre π t)
    (frame : SingularFrame K A) (charts : SmoothCover K t)
    (cmp : CompactComparison π t M f O T Y Z W e) (disk : e = 1) : False :=
  (ne_of_gt (canonical_fibre_euler_gt_one b R r G D P frame charts cmp)) disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.canonical_tangent_h1
#print axioms QHD.StacksBridge.canonical_fibre_euler_gt_one
#print axioms QHD.StacksBridge.no_qhd_canonical
