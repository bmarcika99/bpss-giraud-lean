import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Quotients of nested monomorphisms

The generic third isomorphism theorem below is adapted from
StacksFrontier/CategoryTheory/Sites/Modules/AdicQuotientModuleTower.lean
(Stacks pin 0fda22615cc667db43a1f335ab21abba659c976e).
Only the elementary abelian-category argument is used here, so we do not
need to import that file's derived-tensor and ringed-site developments.
The composite inclusion is allowed to be given as a named morphism w.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.NestedQuotients

variable {D : Type*} [Category D] [Abelian D] {A B M : D}

/-- The inclusion B/A -> M/A, for w = u v. -/
def incl (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    cokernel u ⟶ cokernel w :=
  cokernel.desc u (v ≫ cokernel.π w) (by rw [← Category.assoc, hw, cokernel.condition])

/-- The restriction M/A -> M/B. -/
def proj (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    cokernel w ⟶ cokernel v :=
  cokernel.desc w (cokernel.π v) (by rw [← hw, Category.assoc, cokernel.condition, comp_zero])

@[reassoc (attr := simp)]
theorem π_incl (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    cokernel.π u ≫ incl u v w hw = v ≫ cokernel.π w :=
  cokernel.π_desc _ _ _

@[reassoc (attr := simp)]
theorem π_proj (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    cokernel.π w ≫ proj u v w hw = cokernel.π v :=
  cokernel.π_desc _ _ _

@[simp]
theorem incl_proj (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    incl u v w hw ≫ proj u v w hw = 0 := by
  rw [← cancel_epi (cokernel.π u)]
  simp

instance epi_proj (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    Epi (proj u v w hw) := epi_of_epi_fac (π_proj u v w hw)

instance mono_incl (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w)
    [Mono u] [Mono v] : Mono (incl u v w hw) := by
  subst w
  rw [Preadditive.mono_iff_cancel_zero]
  intro T t ht
  refine zero_of_epi_comp (pullback.snd (cokernel.π u) t) ?_
  have h₁ : (pullback.fst (cokernel.π u) t ≫ v) ≫ cokernel.π (u ≫ v) = 0 := by
    rw [Category.assoc, ← π_incl u v (u ≫ v) rfl, ← Category.assoc,
      pullback.condition,
      Category.assoc, ht, comp_zero]
  have hk := CategoryTheory.Abelian.monoLift_comp (u ≫ v) _ h₁
  have h₂ : CategoryTheory.Abelian.monoLift (u ≫ v) _ h₁ ≫ u =
      pullback.fst (cokernel.π u) t := by
    rw [← cancel_mono v, Category.assoc, hk]
  rw [← pullback.condition, ← h₂, Category.assoc, cokernel.condition, comp_zero]

/-- 0 -> B/A -> M/A -> M/B -> 0. -/
def sequence (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) : ShortComplex D :=
  ShortComplex.mk (incl u v w hw) (proj u v w hw) (incl_proj u v w hw)

private def isCokernel (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w) :
    IsColimit (CokernelCofork.ofπ (proj u v w hw) (incl_proj u v w hw)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun k hk =>
    ⟨cokernel.desc v (cokernel.π w ≫ k) (by
        rw [← Category.assoc, ← π_incl u v w hw, Category.assoc, hk, comp_zero]), by
      rw [← cancel_epi (cokernel.π w), ← Category.assoc, π_proj,
        cokernel.π_desc]⟩

/-- Exactness for the actual named quotient maps. -/
theorem shortExact_sequence (u : A ⟶ B) (v : B ⟶ M) (w : A ⟶ M) (hw : u ≫ v = w)
    [Mono u] [Mono v] : (sequence u v w hw).ShortExact :=
  ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel _ (isCokernel u v w hw))
    (inferInstanceAs (Mono (incl u v w hw)))
    (inferInstanceAs (Epi (proj u v w hw)))

end QHD.StacksBridge.NestedQuotients

#print axioms QHD.StacksBridge.NestedQuotients.shortExact_sequence
