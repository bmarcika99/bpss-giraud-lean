import QHD.StacksBridge.RelativeTangentClosedSections

/-! # Reduction of the actual affine derivations

The evaluation formula for cotangent sections specializes to the
universal differential of a function. The affine tangent equivalence
from RelativeTangent is normalized by that universal differential.
Consequently the image of the special-fibre comparison is exactly
reduction of derivations, on any compatible affine chart.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {X X' S S' : Scheme.{u}}

/-- The cotangent base-change map carries the differential of a
function to the differential of its reduction. -/
theorem fibreDifferentialSection_d (i : X' ⟶ X) (p' : X' ⟶ S') (p : X ⟶ S)
    (g : S' ⟶ S) (h : IsPullback i p' p g) (U : X.Opens) (r : Γ(X,U)) :
    fibreDifferentialSection i p' p g h U (p.universalRelativeDerivation.d r) =
      p'.universalRelativeDerivation.d (i.app U r) := by
  let c := Scheme.Hom.relativeDifferentialsMap i p p' g h.w
  have he := (Scheme.Hom.isRelativeDifferentialsMap_iff_eq i p p' g h.w c).mpr rfl U r
  exact he

/-- Normalization of the already constructed affine tangent equivalence. -/
theorem relativeTangent_affine_apply (p : X ⟶ S) {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (hUV : U ≤ p ⁻¹ᵁ V)
    (s : Γ(relativeTangentSheaf p,U)) (r : Γ(X,U)) :
    letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
    relativeTangent_affine p hU hV hUV s r =
      tangentEvaluation p U s (p.universalRelativeDerivation.d r) := by
  letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
  let b := (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
    p hU hUV hV).choose
  have hb : b.hom.hom (p.universalRelativeDerivation.d r) =
      KaehlerDifferential.D Γ(S,V) Γ(X,U) r :=
    (Stacks.AlgebraicGeometry.AffineDifferentialsIso.existsUnique_affineDifferentialsIso
      p hU hUV hV).choose_spec.1 r
  change (affineDualSections p.relativeDifferentials hU s)
      (b.inv.hom (KaehlerDifferential.D Γ(S,V) Γ(X,U) r)) = _
  rw [← hb]
  have he : b.inv.hom (b.hom.hom (p.universalRelativeDerivation.d r)) =
      p.universalRelativeDerivation.d r :=
    congrArg (fun m => m.hom (p.universalRelativeDerivation.d r)) b.hom_inv_id
  exact congrArg (fun z => tangentEvaluation p U s z) he

/-- On functions, the canonical tangent comparison is literal
reduction: D' (i^# r) = i^# (D r). -/
theorem relativeTangentBaseChange_derivation_eval (i : X' ⟶ X) (p' : X' ⟶ S')
    (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g) (U : X.Opens)
    (s : Γ(relativeTangentSheaf p,U)) (r : Γ(X,U)) :
    tangentEvaluation p' (i ⁻¹ᵁ U)
      ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)
        (fibreUnitSection i (relativeTangentSheaf p) U s))
      (p'.universalRelativeDerivation.d (i.app U r)) =
    i.app U (tangentEvaluation p U s (p.universalRelativeDerivation.d r)) := by
  exact (congrArg (fun w => tangentEvaluation p' (i ⁻¹ᵁ U)
    ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)
      (fibreUnitSection i (relativeTangentSheaf p) U s)) w)
    (fibreDifferentialSection_d i p' p g h U r)).symm.trans
      (relativeTangentBaseChange_eval i p' p g h U s (p.universalRelativeDerivation.d r))

/-- A fibre vector field is in the image precisely if it is the
reduction of an ambient relative derivation. The equation uses the
actual coordinate-ring homomorphism, and not an abstract isomorphism
between the tangent spaces. -/
theorem relativeTangentBaseChange_range_derivations (i : X' ⟶ X) [IsClosedImmersion i]
    (p' : X' ⟶ S') (p : X ⟶ S) (g : S' ⟶ S) (h : IsPullback i p' p g)
    [IsLocallyNoetherian X] [LocallyOfFinitePresentation p]
    {U : X.Opens} (hU : IsAffineOpen U)
    {V : S.Opens} (hV : IsAffineOpen V) (hUV : U ≤ p ⁻¹ᵁ V)
    {V' : S'.Opens} (hV' : IsAffineOpen V') (hUV' : i ⁻¹ᵁ U ≤ p' ⁻¹ᵁ V')
    (v : Γ(relativeTangentSheaf p',i ⁻¹ᵁ U)) :
    letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
    v ∈ Set.range ((relativeTangentBaseChangeMap i p' p g h).app (i ⁻¹ᵁ U)) ↔
    ∃ D : Derivation Γ(S,V) Γ(X,U) Γ(X,U),
      ∀ r : Γ(X,U),
        relativeTangent_affine p' (hU.preimage i) hV' hUV' v (i.app U r) = i.app U (D r) := by
  letI : Algebra Γ(S,V) Γ(X,U) := (p.appLE V U hUV).hom.toAlgebra
  letI : Algebra Γ(S',V') Γ(X',i ⁻¹ᵁ U) := (p'.appLE V' (i ⁻¹ᵁ U) hUV').hom.toAlgebra
  letI : (relativeTangentSheaf p).IsCoherent := relativeTangent_coherent p
  let e := relativeTangent_affine p hU hV hUV
  let e' := relativeTangent_affine p' (hU.preimage i) hV' hUV'
  let c := relativeTangentBaseChangeMap i p' p g h
  let U' := i ⁻¹ᵁ U
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨s,rfl⟩ := fibreUnitSection_surjective i (relativeTangentSheaf p) hU z
    refine ⟨e s,?_⟩
    intro r
    change e' (c.app U' (fibreUnitSection i (relativeTangentSheaf p) U s)) (i.app U r) =
      i.app U (e s r)
    exact (relativeTangent_affine_apply p' (hU.preimage i) hV' hUV' _ _).trans
      ((relativeTangentBaseChange_derivation_eval i p' p g h U s r).trans
        (congrArg (fun z => i.app U z) (relativeTangent_affine_apply p hU hV hUV s r)).symm)
  · rintro ⟨D,hD⟩
    obtain ⟨s,hs⟩ := e.surjective D
    refine ⟨fibreUnitSection i (relativeTangentSheaf p) U s,?_⟩
    apply e'.injective
    apply Derivation.ext
    intro r'
    obtain ⟨r,rfl⟩ := i.app_surjective U hU r'
    change e' (c.app U' (fibreUnitSection i (relativeTangentSheaf p) U s)) (i.app U r) =
      e' v (i.app U r)
    exact (relativeTangent_affine_apply p' (hU.preimage i) hV' hUV' _ _).trans
      ((relativeTangentBaseChange_derivation_eval i p' p g h U s r).trans
        ((congrArg (fun z => i.app U z) (relativeTangent_affine_apply p hU hV hUV s r)).symm.trans
          ((congrArg (fun d : Derivation Γ(S,V) Γ(X,U) Γ(X,U) => i.app U (d r)) hs).trans
            (hD r).symm)))

end QHD.StacksBridge

#print axioms QHD.StacksBridge.fibreDifferentialSection_d
#print axioms QHD.StacksBridge.relativeTangent_affine_apply
#print axioms QHD.StacksBridge.relativeTangentBaseChange_derivation_eval
#print axioms QHD.StacksBridge.relativeTangentBaseChange_range_derivations
