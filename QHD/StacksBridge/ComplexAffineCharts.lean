import QHD.StacksBridge.ComplexPointTopology
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Homeomorph.Defs

/-! # The affine charts are polynomial zero loci

Use the kernel of the chosen presentation, with coefficients evaluated
at the base point. The inverse sends a simultaneous zero to its character
on the entire affine coordinate ring.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 270000

variable {X S : Scheme.{0}} (p : X ⟶ S) (b : complexSpec ⟶ S)
  {U : X.Opens} {ι : Type} (a : ι → Γ(X,U))

def presentation : MvPolynomial ι Γ(S,⊤) →+* Γ(X,U) :=
  MvPolynomial.eval₂Hom (p.appLE ⊤ U le_top).hom a

theorem presentation_surjective
    (gen : ∀ T : Subring Γ(X,U), (∀ r, p.appLE ⊤ U le_top r ∈ T) →
      (∀ j, a j ∈ T) → T = ⊤) :
    Function.Surjective (presentation p a) := by
  have e : (presentation p a).range = ⊤ := by
    apply gen
    · intro r
      exact ⟨MvPolynomial.C r, MvPolynomial.eval₂Hom_C _ _ _⟩
    · intro j
      exact ⟨MvPolynomial.X j, MvPolynomial.eval₂Hom_X' _ _ _⟩
  intro t
  exact e.ge (show t ∈ (⊤ : Subring Γ(X,U)) from trivial)

def coordinates (x : domain p b U) (j : ι) : ℂ := evaluate p b U (a j) x

theorem coordinates_continuous : Continuous (coordinates p b a) :=
  continuous_pi fun j => evaluate_continuous p b U (a j)

def polynomialValue (P : MvPolynomial ι Γ(S,⊤)) (z : ι → ℂ) : ℂ :=
  MvPolynomial.eval₂Hom (constants b) z P

theorem polynomialValue_continuous (P : MvPolynomial ι Γ(S,⊤)) :
    Continuous (polynomialValue b P) := by
  have e : polynomialValue b P = fun z => MvPolynomial.eval z (MvPolynomial.map (constants b) P) :=
    funext fun z => MvPolynomial.eval₂_eq_eval_map (constants b) z P
  rw [e]
  exact MvPolynomial.continuous_eval _

theorem evaluate_polynomial (P : MvPolynomial ι Γ(S,⊤)) (x : domain p b U) :
    evaluate p b U (presentation p a P) x =
      polynomialValue b P (coordinates p b a x) := by
  have hc : (value x.val.hom (U := U) x.property).comp (p.appLE ⊤ U le_top).hom = constants b :=
    RingHom.ext (value_base (U := U) x.val x.property)
  change value x.val.hom (U := U) x.property
    (MvPolynomial.eval₂Hom (p.appLE ⊤ U le_top).hom a P) = _
  rw [MvPolynomial.map_eval₂Hom, hc] <;> rfl

/-- All equations of the affine scheme, evaluated over the chosen embedding. -/
def solutions : Set (ι → ℂ) :=
  ⋂ P : RingHom.ker (presentation p a), {z | polynomialValue b P.val z = 0}

theorem solutions_closed : IsClosed (solutions p b a) := by
  unfold solutions
  apply isClosed_iInter
  intro P
  exact isClosed_eq (polynomialValue_continuous b P.val) continuous_const

theorem coordinates_solve (x : domain p b U) : coordinates p b a x ∈ solutions p b a := by
  unfold solutions
  refine Set.mem_iInter.mpr ?_
  intro P
  change polynomialValue b P.val (coordinates p b a x) = 0
  rw [← evaluate_polynomial, RingHom.mem_ker.mp P.property, map_zero] <;> rfl

def toSolutions (x : domain p b U) : solutions p b a :=
  ⟨coordinates p b a x, coordinates_solve p b a x⟩

variable (hU : IsAffineOpen U) (onto : Function.Surjective (presentation p a))

include hU onto in
theorem coordinates_injective : Function.Injective (coordinates p b a) := by
  intro x y he
  apply Subtype.ext
  refine affine_point_ext hU (x := x.val) (y := y.val) x.property y.property ?_
  intro s
  obtain ⟨P, rfl⟩ := onto s
  change evaluate p b U (presentation p a P) x = evaluate p b U (presentation p a P) y
  rw [evaluate_polynomial, evaluate_polynomial, he]

include hU onto in
theorem solutions_bijective [IsAffine S] : Function.Bijective (toSolutions p b a) := by
  constructor
  · intro x y he
    apply coordinates_injective p b a hU onto
    exact congrArg Subtype.val he
  intro z
  let π := presentation p a
  let ψ := MvPolynomial.eval₂Hom (constants b) z.val
  have le : RingHom.ker π ≤ RingHom.ker ψ := by
    intro P hP
    exact RingHom.mem_ker.mpr (Set.mem_iInter.mp z.property ⟨P, hP⟩)
  let φ := π.liftOfSurjective onto ⟨ψ, le⟩
  have e (P) : φ (π P) = ψ P := RingHom.liftOfSurjective_comp_apply π onto ⟨ψ, le⟩ P
  have hb (r : Γ(S,⊤)) : φ (p.appLE ⊤ U le_top r) = constants b r := by
    have hc : π (MvPolynomial.C r) = p.appLE ⊤ U le_top r := MvPolynomial.eval₂Hom_C _ _ _
    rw [← hc, e]
    exact MvPolynomial.eval₂Hom_C _ _ _
  obtain ⟨x, hx, hφ⟩ := point_of_character p b hU φ hb
  refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
  funext j
  have hj : π (MvPolynomial.X j) = a j := MvPolynomial.eval₂Hom_X' _ _ _
  change value x.hom hx (a j) = z.val j
  rw [hφ, ← hj, e]
  exact MvPolynomial.eval₂Hom_X' _ _ _

include hU onto in
theorem continuous_of_coordinates {Z : Type*} [TopologicalSpace Z] (F : Z → domain p b U)
    (hc : Continuous (coordinates p b a ∘ F)) : Continuous F := by
  have ht : Continuous fun z => (F z).val := by
    refine continuous_in_affine hU (fun z => (F z).val) (fun z => (F z).property) ?_
    intro r
    obtain ⟨P, rfl⟩ := onto r
    have e : (fun z => value (F z).val.hom (U := U) (F z).property (presentation p a P)) =
        polynomialValue b P ∘ (coordinates p b a ∘ F) :=
      funext fun z => evaluate_polynomial p b a P (F z)
    rw [e]
    exact (polynomialValue_continuous b P).comp hc
  exact ht.subtype_mk (fun z => (F z).property)

def affineChart [IsAffine S] (hU : IsAffineOpen U)
    (onto : Function.Surjective (presentation p a)) :
    domain p b U ≃ₜ solutions p b a := by
  let e := Equiv.ofBijective (toSolutions p b a) (solutions_bijective p b a hU onto)
  refine ⟨e, (coordinates_continuous p b a).subtype_mk (coordinates_solve p b a), ?_⟩
  apply continuous_of_coordinates p b a hU onto
  have he : coordinates p b a ∘ e.invFun =
      (Subtype.val : solutions p b a → ι → ℂ) := by
    funext z
    change coordinates p b a (e.symm z) = z.val
    exact congrArg Subtype.val (e.apply_symm_apply z)
  rw [he]
  exact continuous_subtypeVal

include hU onto in
theorem coordinates_closedEmbedding [IsAffine S] :
    Topology.IsClosedEmbedding (coordinates p b a) := by
  have he : (Subtype.val : solutions p b a → ι → ℂ) ∘
      (affineChart p b a hU onto : domain p b U → solutions p b a) =
        coordinates p b a := by
    funext x
    rfl
  rw [← he]
  exact (solutions_closed p b a).isClosedEmbedding_subtypeVal.comp
    (affineChart p b a hU onto).isClosedEmbedding

end QHD.StacksBridge.Analytification
