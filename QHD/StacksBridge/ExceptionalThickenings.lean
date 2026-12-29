import QHD.StacksBridge.ResolutionStabilization
import StacksFrontier.AlgebraicGeometry.ClosedImmersionCohomology.Basic
import StacksFrontier.AlgebraicGeometry.FormalGeometry.CompletionFullyFaithful.SectionsComplete

/-!
# Realizing ideal-power quotients on the actual closed subschemes

For J the ideal of a reduced exceptional Cartier divisor, the closed scheme
cut out by J^n is nE. The quotient F/J^nF is its pushed-forward restriction.
Use the canonical closed-immersion cohomology comparison, retaining the
base-ring action. The theorem below composes this comparison with the actual
restriction isomorphism constructed in ResolutionStabilization.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Cohomology.FormalFunctions Stacks.Algebraization
open scoped ModuleCat.Algebra

universe u

namespace QHD.StacksBridge

/-- The actual closed subscheme defined by the n-th ideal power. -/
abbrev thickening {X : Scheme.{u}} (J : X.IdealSheafData) (n : ℕ) : Scheme.{u} :=
  (J ^ n).subscheme

/-- Its actual closed immersion in X. -/
abbrev thickeningι {X : Scheme.{u}} (J : X.IdealSheafData) (n : ℕ) :
    thickening J n ⟶ X := (J ^ n).subschemeι

/-- A quotient by an ideal power is the pushforward of the restriction to
    its closed subscheme. -/
def quotientIsoThickeningPushforward {X : Scheme.{u}} (J : X.IdealSheafData)
    (n : ℕ) (F : X.Modules) [F.IsQuasicoherent] :
    idealPowerQuotient J n F ≅
      (Scheme.Modules.pushforward (thickeningι J n)).obj
        ((Scheme.Modules.pullback (thickeningι J n)).obj F) :=
  idealQuotientPushforwardIso J n F (thickeningι J n)
    (Scheme.IdealSheafData.ker_subschemeι (J ^ n))

private theorem base_ring_map_comp {A : Type u} [CommRing A]
    {Z X : Scheme.{u}} (v : Z ⟶ X) (f : X ⟶ Spec (.of A)) :
    baseRingHom A (v ≫ f) = v.appTop.hom.comp (baseRingHom A f) := by
  change ((Scheme.ΓSpecIso (.of A)).inv ≫ (v ≫ f).appTop).hom = _
  rw [Scheme.Hom.comp_appTop, ← Category.assoc] <;> rfl

/-- The cohomology comparison is linear over the original base ring A. -/
def quotientCohomologyIsoThickening {A : Type u} [CommRing A]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of A)) (J : X.IdealSheafData)
    (n p : ℕ) (F : X.Modules) [F.IsQuasicoherent] :
    cohomologyOverBase A f p (idealPowerQuotient J n F) ≅
      cohomologyOverBase A (thickeningι J n ≫ f) p
        ((Scheme.Modules.pullback (thickeningι J n)).obj F) := by
  let v := thickeningι J n
  let G := (Scheme.Modules.pullback v).obj F
  haveI : IsClosedImmersion v := inferInstanceAs (IsClosedImmersion ((J ^ n).subschemeι))
  let C := (Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p
  let e1 := (ModuleCat.restrictScalars (baseRingHom A f)).mapIso
    (C.mapIso (quotientIsoThickeningPushforward J n F))
  let e2 := (ModuleCat.restrictScalars (baseRingHom A f)).mapIso
    (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward v G p)
  let e3 := ModuleCat.restrictScalarsComp'App (baseRingHom A f) v.appTop.hom
    (baseRingHom A (v ≫ f)) (base_ring_map_comp v f)
    (((Stacks.Cohomology.AffineBase.moduleGlobalSections (thickening J n)).rightDerived p).obj G)
  exact e1 ≪≫ e2 ≪≫ e3.symm

/-- Actual cohomology on the exceptional thickening stabilizes for all
    sufficiently large n. No numerical cohomology model is used. -/
theorem eventual_resolution_h1_equiv_thickening {A : Type u} [CommRing A]
    [IsLocalRing A] [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    [IsProper f] (J : X.IdealSheafData) (F : X.Modules) [F.IsCoherent]
    (hproj : HasProjectiveEmbedding A X)
    (hclosed : topologicalKrullDim (f.fiber (IsLocalRing.closedPoint A)) ≤ ((1 : ℕ) : WithBot ℕ∞))
    (hpunctured : ∀ q : PrimeSpectrum A, q ≠ IsLocalRing.closedPoint A →
      topologicalKrullDim (f.fiber q) ≤ ((0 : ℕ) : WithBot ℕ∞))
    (hE : (J.support : Set X) = f.base ⁻¹' {IsLocalRing.closedPoint A}) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Nonempty
      (cohomologyOverBase A f 1 F ≃ₗ[A]
        cohomologyOverBase A (thickeningι J n ≫ f) 1
          ((Scheme.Modules.pullback (thickeningι J n)).obj F)) := by
  have : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨N, hN⟩ := eventual_bijective_resolution_h1 f J F hproj hclosed hpunctured hE
  exact ⟨N, fun n hn => ⟨(resolutionH1RestrictionEquiv f J F n (hN n hn)).trans
    (quotientCohomologyIsoThickening f J n 1 F).toLinearEquiv⟩⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.quotientIsoThickeningPushforward
#print axioms QHD.StacksBridge.quotientCohomologyIsoThickening
#print axioms QHD.StacksBridge.eventual_resolution_h1_equiv_thickening
