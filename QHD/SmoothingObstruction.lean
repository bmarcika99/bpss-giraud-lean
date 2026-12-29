import QHD.StacksBridge.NormalBundle
import QHD.StacksBridge.LogResolution
import QHD.Deformation.LiftingDefect
import QHD.Deformation.WahlComparison

/-!
# Multi-node obstruction under explicit geometric hypotheses

The conclusion of no_qhd_data concerns a resolution with a matching
one-parameter presentation and global comparison. To obtain the
unconditional geometric theorem it remains to construct these data from
a smoothing, including rationality and the classification of its graph.
Neither the strict logarithmic inequality nor a formula or positivity
for the lifting defect is a hypothesis.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w' w'' w₀

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
variable {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
variable {E : ι → X.IdealSheafData} {O S L T N : X.Modules}

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] [Algebra ℚ K] [CharZero K]
  [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
  {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

theorem tangent_h1 (r : ExceptionalFamily f E) (G : LogGeometry ρ f E M O S L)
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

/-- Wahl's special-case identity from the normal-line calculation and
the explicit global comparisons. The Euler number of the Milnor fibre
is still a variable. -/
theorem defect_formula (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry ρ f E M O S L)
    (D : TangentRestriction G.component M S T N) {β : ℤ}
    (c : GlobalComparison (Fintype.card ι) (hDim ρ f 1 T) β) :
    β = (hDim ρ f 1 S : ℤ) + M.matrixFramingSum + 2 * (c.fibreEuler - 1) :=
  wahl_formula M (tangent_h1 r G D (abc_diagonal_bounds b R).1) c

/-- With the indicated geometric comparison, a positive defect forces
the Milnor fibre to have Euler number strictly greater than one. -/
theorem fibre_euler_gt_one (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry ρ f E M O S L)
    (D : TangentRestriction G.component M S T N) {β : ℤ}
    (c : GlobalComparison (Fintype.card ι) (hDim ρ f 1 T) β) (hβ : 0 < β) :
    1 < c.fibreEuler := by
  have h := logarithmic_bound r b R G
  have e := defect_formula b R r G D c
  omega

variable {P₀ : Type w₀} [CommRing P₀] [Algebra K P₀]
  {B : Type w} [CommRing B] [Algebra K B]
  {U : Type w'} [AddCommGroup U] [Module K U] [Module B U] [SMulCommClass K B U]
  {V : Type w''} [AddCommGroup V] [Module K V] [Module B V] [SMulCommClass K B V]

/-- End of the conditional reduction. The local family and the global
comparison must use the very same lifting quotient. -/
theorem no_qhd_data (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (G : LogGeometry ρ f E M O S L)
    (D : TangentRestriction G.component M S T N) (t : B) (J : U →ₗ[K] V)
    (P : ParameterData t J P₀)
    (c : GlobalComparison (Fintype.card ι) (hDim ρ f 1 T)
      (Module.finrank K (LinearMap.range (central t J))))
    (disk : c.fibreEuler = 1) : False := by
  have hp := defect_positive t J P
  have hb : 0 < (Module.finrank K (LinearMap.range (central t J)) : ℤ) := by exact_mod_cast hp
  exact (ne_of_gt (fibre_euler_gt_one b R r G D c hb)) disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.tangent_h1
#print axioms QHD.StacksBridge.defect_formula
#print axioms QHD.StacksBridge.fibre_euler_gt_one
#print axioms QHD.StacksBridge.no_qhd_data
