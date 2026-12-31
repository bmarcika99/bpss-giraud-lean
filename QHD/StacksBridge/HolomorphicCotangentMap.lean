import QHD.StacksBridge.HolomorphicComparisonMap
import StacksFrontier.AlgebraicGeometry.AffineDifferentialsIso.Vanishing
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.CotangentSheafComparison
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The cotangent map of analytification

Evaluate regular functions and differentiate them in the holomorphic
charts. The Leibniz rule and the vanishing on sections from the base
let us factor this operation through the algebraic cotangent sheaf.
-/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace IsManifold
open Stacks.Cohomology.FormalFunctions (baseRingHom)
open scoped Manifold ContDiff

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

section Gradient

variable {V : Type} [TopologicalSpace V] [ChartedSpace CPlane V]
  [IsManifold 𝓘(ℂ, CPlane) ∞ V]

def holoDerivative (U : Opens V) (a : holoRing U) : formsOver covectorLaw U :=
  holoGrad U a

theorem holoDerivative_add (U : Opens V) (a b : holoRing U) :
    holoDerivative U (a + b) = holoDerivative U a + holoDerivative U b :=
  map_add (holoGrad U) a b

theorem holoDerivative_mul (U : Opens V) (a b : holoRing U) :
    holoDerivative U (a * b) =
      a • holoDerivative U b + b • holoDerivative U a := by
  apply Subtype.ext
  funext x
  have ha := a.property x.val x.val x.property (mem_chart_source CPlane x.val)
  have hb := b.property x.val x.val x.property (mem_chart_source CPlane x.val)
  have e : readForm functionLaw (fun y => a.val y * b.val y) x.val =
      readForm functionLaw a.val x.val * readForm functionLaw b.val x.val :=
    readForm_scale functionLaw a.val b.val x.val
  change fderiv ℂ (readForm functionLaw (fun y => a.val y * b.val y) x.val)
      (surfaceChart x.val x.val) =
    a.val x • fderiv ℂ (readForm functionLaw b.val x.val) (surfaceChart x.val x.val) +
    b.val x • fderiv ℂ (readForm functionLaw a.val x.val) (surfaceChart x.val x.val)
  rw [e, fderiv_mul (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp)),
    readForm_self functionLaw a.val x.property, readForm_self functionLaw b.val x.property]

end Gradient

variable {X : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  [IsManifold 𝓘(ℂ, CPlane) ∞ V]
  (p : X ⟶ Spec (.of ℂ)) (f : holoSpace V ⟶ X.toRingedSpace) (h : OverComplex p f)

def regularDerivative (U : X.Opens) (s : Γ(X,U)) : formsOver covectorLaw (holoOpen f U) :=
  holoDerivative _ (holomorphicValue f U s)

theorem regularDerivative_add (U : X.Opens) (a b : Γ(X,U)) :
    regularDerivative f U (a + b) = regularDerivative f U a + regularDerivative f U b := by
  unfold regularDerivative
  rw [map_add, holoDerivative_add]

theorem regularDerivative_mul (U : X.Opens) (a b : Γ(X,U)) :
    regularDerivative f U (a * b) =
      holomorphicValue f U a • regularDerivative f U b +
      holomorphicValue f U b • regularDerivative f U a := by
  unfold regularDerivative
  rw [map_mul, holoDerivative_mul]

theorem regularDerivative_res {U W : X.Opens} (i : W ≤ U) (s : Γ(X,U)) :
    regularDerivative f W (X.presheaf.map (homOfLE i).op s) =
      restrictForm covectorLaw (show holoOpen f W ≤ holoOpen f U from fun _ h => i h)
        (regularDerivative f U s) := by
  unfold regularDerivative
  rw [holomorphicValue_res]
  exact differential_restrict gradientOp
    (show holoOpen f W ≤ holoOpen f U from fun _ h => i h) (holomorphicValue f U s)

include h in
theorem regularDerivative_base (W : (Spec (.of ℂ)).Opens) (a : Γ(Spec (.of ℂ),W)) :
    regularDerivative f (p ⁻¹ᵁ W) (p.app W a) = 0 := by
  by_cases hw : ∃ x, x ∈ W
  · obtain ⟨x, hx⟩ := hw
    letI : Subsingleton (Spec (.of ℂ)) := inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
    have ht : W = ⊤ := top_unique fun y _ => (Subsingleton.elim x y) ▸ hx
    subst W
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).2 a
    change holoDerivative (⊤ : Opens V) (holomorphicValue f ⊤ (baseRingHom ℂ p z)) = 0
    rw [h z]
    exact gradient_constant (⊤ : Opens V) z
  · apply Subtype.ext
    funext y
    exact (hw ⟨p (f.hom.base y.val), y.property⟩).elim

def analyticDerivation :
    PresheafOfModulesOfCommRing.Derivation (directForms f covectorLaw).val p.c where
  d {U} := AddMonoidHom.mk' (regularDerivative f U.unop) (regularDerivative_add f U.unop)
  d_mul {_} a b := regularDerivative_mul f _ a b
  d_map {_ _} i s := regularDerivative_res f i.unop.le s
  d_app {W} a := regularDerivative_base p f h W.unop a

def cotangentMorphism : p.relativeDifferentials ⟶ directForms f covectorLaw :=
  (Scheme.Hom.existsUnique_hom_relativeDifferentials p (directForms f covectorLaw)
    (Stacks.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation p _
      (analyticDerivation p f h))).choose

theorem cotangentMorphism_d (U : X.Opens) (s : Γ(X,U)) :
    (cotangentMorphism p f h).val.app (op U)
      ((Scheme.Hom.universalRelativeDerivation p).d (X := op U) s) =
        regularDerivative f U s :=
  PresheafOfModulesOfCommRing.Derivation.congr_d
    (Scheme.Hom.existsUnique_hom_relativeDifferentials p (directForms f covectorLaw)
      (Stacks.AlgebraicGeometry.AffineDifferentialsIso.toStructuralDerivation p _
        (analyticDerivation p f h))).choose_spec.1 s

end QHD.StacksBridge.HodgeComparison
