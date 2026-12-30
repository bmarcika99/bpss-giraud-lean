import QHD.StacksBridge.AffineComponentLifts
import QHD.StacksBridge.ProjectiveComponents
import StacksFrontier.AlgebraicGeometry.ProjTrivialization.Basic

/-! # A single generator on the affine part of a projective line

The degree-one form used to trivialize the line may depend on both the
open and the curve. Stacks ProjTrivialization.trivializingEquiv works on
any smaller open and for either sign of the degree. Closed immersion
surjectivity lifts the coefficient to the ambient affine ring. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.ProjectiveCohomology
open scoped ModuleCat.Algebra

universe u v
namespace QHD.StacksBridge
open QHD.Numerical

attribute [local instance] MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K A : Type u} [Field K] [CommRing A]
    {X : Scheme.{u}} {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {E : ι → X.IdealSheafData} {L : X.Modules} {M : Intersection ι}
    {d : ICycle ι} {C : ι → EmbeddedLine ρ f}

def EmbeddedLine.InChart (Y : EmbeddedLine ρ f) (U : X.Opens) : Prop :=
  ∃ g : polyGrading K 1 1, Y.j ⁻¹ᵁ U ≤ Proj.basicOpen (polyGrading K 1) g.val

private def lineTrivialization (g : polyGrading K 1 1) (n : ℤ)
    (V : (pLine K).Opens) (hV : V ≤ Proj.basicOpen (polyGrading K 1) g.val) :
    Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)] Γ(pLineTwist K n,V) := by
  have e : Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)] Γ(pLineTwist K (n * ((1 : ℕ) : ℤ)),V) :=
    Stacks.AlgebraicGeometry.ProjTrivialization.trivializingEquiv
      (polyGrading K 1) g.property n hV
  have hn : n * ((1 : ℕ) : ℤ) = n := by
    change n * (1 : ℤ) = n
    exact mul_one n
  -- Transport the entire linear equivalence, including its dependent module instances.
  exact Eq.mp (congrArg (fun k : ℤ =>
    Γ(pLine K,V) ≃ₗ[Γ(pLine K,V)] Γ(pLineTwist K k,V)) hn) e

theorem EmbeddedLine.generator (Y : EmbeddedLine ρ f) (U : X.affineOpens)
    (h : Y.InChart U.val) (n : ℤ) :
    ∃ g : Γ(Y.push n,U.val), ∀ z : Γ(Y.push n,U.val), ∃ c : Γ(X,U.val), z = c • g := by
  letI : IsClosedImmersion Y.j := Y.closed
  obtain ⟨l,hl⟩ := h
  let V := Y.j ⁻¹ᵁ U.val
  let e := lineTrivialization l n V hl
  refine ⟨e 1,?_⟩
  intro z
  obtain ⟨r,hr⟩ := e.surjective z
  obtain ⟨c,hc⟩ := Y.j.app_surjective U.val U.property r
  refine ⟨c,?_⟩
  change (z : Γ(pLineTwist K n,V)) = (Y.j.app U.val c) • e 1
  rw [hc,← map_smul,smul_eq_mul,mul_one,hr]

theorem ComponentTwists.cyclic_on (h : ComponentTwists C E M L d)
    (U : X.affineOpens) (i : ι) (hC : (C i).InChart U.val) :
    OpenCech.FramedOpen.Cyclic E L U i := by
  obtain ⟨e⟩ := h 0 i le_rfl
  obtain ⟨g,hg⟩ := (C i).generator U hC (d i - M.irow 0 i)
  refine ⟨e.inv.app U.val g,?_⟩
  intro z
  obtain ⟨c,hc⟩ := hg (e.hom.app U.val z)
  refine ⟨c,?_⟩
  have he := congrArg (e.inv.app U.val) hc
  rw [← OpenCech.comp_apply,e.hom_inv_id,Scheme.Modules.Hom.app_smul] at he
  exact he

end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.generator
#print axioms QHD.StacksBridge.ComponentTwists.cyclic_on
