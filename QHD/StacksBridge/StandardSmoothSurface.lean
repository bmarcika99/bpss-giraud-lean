import QHD.StacksBridge.SubmersiveSurfaceJacobian
import QHD.StacksBridge.ProjectiveAnalyticSurface
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Local equations for a smooth morphism of relative dimension two

On a standard smooth affine open a single choice of coordinates and
relations works at every complex point. The relations generate the
entire kernel, so no additional localization is necessary.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 350000

theorem finite_surface_presentation {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    (hs : Algebra.IsStandardSmoothOfRelativeDimension 2 R B) :
    ∃ (n m : ℕ) (P : Algebra.SubmersivePresentation R B (Fin n) (Fin m)),
      P.dimension = 2 := by
  obtain ⟨ι, σ, hσ, hι, P, hd⟩ := hs.out
  letI : Fintype ι := @Fintype.ofFinite ι hι
  letI : Fintype σ := @Fintype.ofFinite σ hσ
  refine ⟨Fintype.card ι, Fintype.card σ,
    P.reindex (Fintype.equivFin ι).symm (Fintype.equivFin σ).symm, ?_⟩
  change Nat.card ι - Nat.card σ = 2 at hd
  change Nat.card (Fin (Fintype.card ι)) - Nat.card (Fin (Fintype.card σ)) = 2
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hd

variable {X S : Scheme.{0}} (p : X ⟶ S) {U : X.Opens}

theorem standard_smooth_parameters
    (hs : RingHom.IsStandardSmoothOfRelativeDimension 2 (p.appLE ⊤ U le_top).hom) :
    ∃ (n m : ℕ) (r : Fin n → Γ(X,U)) (i j : Fin n)
      (Q : Fin m → MvPolynomial (Fin n) Γ(S,⊤)),
      i ≠ j ∧ Function.Surjective (presentation p r) ∧
      Ideal.span (Set.range Q) = RingHom.ker (presentation p r) ∧
      ∀ (b : complexSpec ⟶ S) (y : domain p b U),
        Function.Bijective (fderiv ℂ (fun z => (projectPair i j z, equations b Q z))
          (coordinates p b r y)) := by
  letI : Algebra Γ(S,⊤) Γ(X,U) := (p.appLE ⊤ U le_top).hom.toAlgebra
  have halg : Algebra.IsStandardSmoothOfRelativeDimension 2 Γ(S,⊤) Γ(X,U) :=
    RingHom.IsStandardSmoothOfRelativeDimension.toAlgebra 2 hs
  obtain ⟨n, m, P, hd⟩ := finite_surface_presentation halg
  obtain ⟨i, j, hij, _, _, cover⟩ := two_free_coordinates P.map P.map_inj
    (show Nat.card (Fin n) - Nat.card (Fin m) = 2 from hd)
  refine ⟨n, m, P.val, i, j, P.relation, hij, ?_, ?_, ?_⟩
  · exact P.aeval_val_surjective
  · exact P.span_range_relation_eq_ker.trans P.ker_eq_ker_aeval_val
  · intro b y
    let ψ := value y.val.hom (U := U) y.property
    have he (F : MvPolynomial (Fin n) Γ(S,⊤)) :
        ψ (MvPolynomial.aeval P.val F) = polynomialValue b F (coordinates p b P.val y) :=
      evaluate_polynomial p b P.val F y
    exact submersive_surface_jacobian b P (coordinates p b P.val y) ψ he hd i j cover

variable {p} {b : complexSpec ⟶ S}

theorem surface_equations_of_standard_smooth (x : Point p b)
    (hU : IsAffineOpen U) (hx : center x ∈ U)
    (hs : RingHom.IsStandardSmoothOfRelativeDimension 2 (p.appLE ⊤ U le_top).hom) :
    HasSurfaceEquations x := by
  obtain ⟨n, m, r, i, j, Q, _, onto, gen, jac⟩ := standard_smooth_parameters p (U := U) hs
  refine ⟨n, m, U, hx, r, i, j, Q, 1, hU, onto, ?_, ?_, ?_, jac b ⟨x, hx⟩⟩
  · unfold polynomialValue
    rw [map_one]
    exact one_ne_zero
  · intro k
    apply RingHom.mem_ker.mp
    rw [← gen]
    exact Ideal.subset_span ⟨k, rfl⟩
  · intro q hq
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, gen]
    exact hq

/-- On a one-point base the target open of a standard smooth
neighbourhood of a point is the whole base. -/
theorem surface_equations_of_relative_dimension [Subsingleton S]
    [SmoothOfRelativeDimension 2 p] (x : Point p b) : HasSurfaceEquations x := by
  obtain ⟨W, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension
      (n := 2) (f := p) (center x)
  have hw : W = ⊤ := by
    apply top_unique
    intro s _
    rw [Subsingleton.elim s (p (center x))]
    exact e hx
  subst W
  exact surface_equations_of_standard_smooth x hV hx hs

end QHD.StacksBridge.Analytification
