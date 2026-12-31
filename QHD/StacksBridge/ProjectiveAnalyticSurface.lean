import QHD.StacksBridge.ProjectiveAnalytification
import QHD.StacksBridge.AnalyticJacobianChart
import QHD.StacksBridge.AnalyticStructureComparison
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # From equations on the scheme to the analytic surface

The remaining local algebra input is stated on affine presentations.
The equations may generate the kernel after localization at a single
element nonzero at the point. No atlas or comparison map is part of
that input.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open scoped Topology ContDiff Manifold

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

section Local

variable {X S : Scheme.{0}} {p : X ⟶ S} {b : complexSpec ⟶ S} {U : X.Opens}
  {ι J : Type} (a : ι → Γ(X,U)) (P : J → MvPolynomial ι Γ(S,⊤))

theorem local_equations {z : ι → ℂ} (d : MvPolynomial ι Γ(S,⊤))
    (hd : polynomialValue b d z ≠ 0) (hp : ∀ k, presentation p a (P k) = 0)
    (gen : ∀ Q ∈ RingHom.ker (presentation p a),
      ∃ n : ℕ, d ^ n * Q ∈ Ideal.span (Set.range P)) :
    ∀ᶠ y in 𝓝 z, y ∈ solutions p b a ↔ equations b P y = 0 := by
  filter_upwards [(polynomialValue_continuous b d).continuousAt.eventually_ne hd] with y hy
  constructor
  · intro h
    funext k
    exact Set.mem_iInter.mp h ⟨P k, RingHom.mem_ker.mpr (hp k)⟩
  · intro h
    unfold solutions
    let ψ := MvPolynomial.eval₂Hom (constants b) y
    have le : Ideal.span (Set.range P) ≤ RingHom.ker ψ := by
      apply Ideal.span_le.mpr
      rintro _ ⟨k, rfl⟩
      exact RingHom.mem_ker.mpr (congrFun h k)
    apply Set.mem_iInter.mpr
    intro Q
    obtain ⟨n, hn⟩ := gen Q.val Q.property
    have he : ψ (d ^ n * Q.val) = 0 := RingHom.mem_ker.mp (le hn)
    rw [map_mul, map_pow] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero n (show ψ d ≠ 0 from hy))

/-- A finite presentation with local equations and an invertible
augmented Jacobian at the specified point. -/
def HasSurfaceEquations (x : Point p b) : Prop :=
  ∃ (n m : ℕ) (V : X.Opens) (hx : center x ∈ V) (r : Fin n → Γ(X,V))
    (i j : Fin n) (Q : Fin m → MvPolynomial (Fin n) Γ(S,⊤))
    (d : MvPolynomial (Fin n) Γ(S,⊤)),
    IsAffineOpen V ∧ Function.Surjective (presentation p r) ∧
    polynomialValue b d (coordinates p b r ⟨x, hx⟩) ≠ 0 ∧
    (∀ k, presentation p r (Q k) = 0) ∧
    (∀ q ∈ RingHom.ker (presentation p r), ∃ l : ℕ, d ^ l * q ∈ Ideal.span (Set.range Q)) ∧
    Function.Bijective (fderiv ℂ (fun z => (projectPair i j z, equations b Q z))
      (coordinates p b r ⟨x, hx⟩))

theorem chart_of_surface_equations [IsAffine S] (x : Point p b) (hx : HasSurfaceEquations x) :
    ∃ e : OpenPartialHomeomorph (Point p b) CPlane, x ∈ e.source ∧ IsSurfaceChart e := by
  obtain ⟨n, m, V, h, r, i, j, Q, d, hV, onto, hd, hp, gen, hj⟩ := hx
  let z := coordinates p b r ⟨x, h⟩
  let f := fun y => (projectPair i j y, equations b Q y)
  let L := (LinearEquiv.ofBijective (fderiv ℂ f z).toLinearMap hj).toContinuousLinearEquiv
  have hf : ContDiff ℂ ω f := (projectPair_smooth i j).prodMk (equations_smooth b Q)
  have he : (L : (Fin n → ℂ) →L[ℂ] (CPlane × (Fin m → ℂ))) = fderiv ℂ f z := by
    apply ContinuousLinearMap.ext
    intro y
    rfl
  have jac : HasFDerivAt f (L : (Fin n → ℂ) →L[ℂ] (CPlane × (Fin m → ℂ))) z := by
    rw [he]
    exact (hf.differentiable (ne_of_beq_false rfl) z).hasFDerivAt
  exact surfaceChart_of_jacobian (p := p) (b := b) ⟨x, h⟩ hV r onto i j Q
    (local_equations r Q d hd hp gen) L jac

end Local

variable {K : Type} [Field K] [Algebra K ℂ] {X : Scheme.{0}} (p : X ⟶ Spec (.of K))

abbrev complexManifoldSpace : TopCat.{0} :=
  TopCat.of (Point (complexProjection p) (𝟙 complexSpec))

/-- The projective topology, manifold and identification of the sheaves
all refer to the complex points of the same scalar extension. -/
theorem projective_surface_of_equations (hp : IsProjectiveMorphism p)
    (h : ∀ x : Point (complexProjection p) (𝟙 complexSpec), HasSurfaceEquations x) :
    CompactSpace (complexManifoldSpace p) ∧ T2Space (complexManifoldSpace p) ∧
    SecondCountableTopology (complexManifoldSpace p) ∧
    ∃ c : ChartedSpace CPlane (complexManifoldSpace p),
      letI := c
      IsManifold 𝓘(ℂ, CPlane) ∞ (complexManifoldSpace p) ∧
      Nonempty ((analytification p).sheaf ≅ holoStructure (complexManifoldSpace p)) := by
  obtain ⟨hc, ht, hs⟩ := complexFibre_topology p hp
  have cov := fun x => chart_of_surface_equations x (h x)
  exact ⟨hc, ht, hs, surfaceAtlas cov, surfaceAtlas_manifold cov, ⟨surfaceStructureIso cov⟩⟩

end QHD.StacksBridge.Analytification
