import QHD.StacksBridge.ComponentCohomology

/-! The projective-line cohomology hypotheses follow from actual
identifications of sheaves on X. The coefficient action is compared
through K → A → Γ(X) → Γ(ℙ¹), before passing to linear equivalences. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.ProjectiveCohomology Stacks.ProjectiveSpace.Cohomology
open Stacks.Cohomology.FormalFunctions Stacks.Cohomology.AffineBase
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

abbrev pLine (K : Type u) [Field K] : Scheme.{u} :=
  AlgebraicGeometry.Proj (polyGrading K 1)

abbrev pLineTwist (K : Type u) [Field K] (d : ℤ) : (pLine K).Modules :=
  ProjectiveSpectrum.Proj.twistingSheaf (polyGrading K 1) d

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
variable (ρ : K →+* A) (f : X ⟶ Spec (.of A))

structure EmbeddedLine where
  j : pLine K ⟶ X
  closed : IsClosedImmersion j
  scalars : coeffScalar K 1 = j.appTop.hom.comp ((baseRingHom A f).comp ρ)

variable {ρ f}

def EmbeddedLine.push (C : EmbeddedLine ρ f) (d : ℤ) : X.Modules :=
  (Scheme.Modules.pushforward C.j).obj (pLineTwist K d)

def EmbeddedLine.cohomology (C : EmbeddedLine ρ f) (d : ℤ) (p : ℕ) :
    fieldH ρ f p (C.push d) ≅ P1Coh K d p := by
  letI : IsClosedImmersion C.j := C.closed
  let φ := (baseRingHom A f).comp ρ
  let H := ((Stacks.Cohomology.AffineBase.moduleGlobalSections X).rightDerived p).obj (C.push d)
  let H' := ((Stacks.Cohomology.AffineBase.moduleGlobalSections (pLine K)).rightDerived p).obj (pLineTwist K d)
  let e₁ := ModuleCat.restrictScalarsComp'App ρ (baseRingHom A f) φ rfl H
  let e₂ := (ModuleCat.restrictScalars φ).mapIso
    (Stacks.Cohomology.ClosedImmersion.cohomologyObjIsoPushforward C.j (pLineTwist K d) p)
  let e₃ := ModuleCat.restrictScalarsComp'App φ C.j.appTop.hom (coeffScalar K 1) C.scalars H'
  exact e₁.symm ≪≫ e₂ ≪≫ e₃.symm

variable {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- The same closed immersion is used for every twist on a given
component. The remaining geometric assertion is the degree formula
as an isomorphism of sheaves. -/
def ComponentTwists (C : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (M : Intersection ι) (F : X.Modules) (d : ICycle ι) : Prop :=
  ∀ B i, 0 ≤ B → Nonempty (onComponent E F B i ≅ (C i).push (d i - M.irow B i))

theorem ComponentTwists.restrictions {C : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {M : Intersection ι} {F : X.Modules} {d : ICycle ι}
    (h : ComponentTwists C E M F d) : ProjectiveLineRestrictions ρ f E M F d := by
  intro B i hB
  obtain ⟨e⟩ := h B i hB
  let a (p : ℕ) := (fieldEquiv ρ f p e).trans
    ((C i).cohomology (d i - M.irow B i) p).toLinearEquiv
  exact ⟨⟨a 0⟩,⟨a 1⟩⟩

end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.cohomology
#print axioms QHD.StacksBridge.ComponentTwists.restrictions
