import QHD.StacksBridge.AnalyticPointSupport

/-! # Two successive cuts and vanishing for the powers on a surface

The first pencil gives the hyperplane quotients. Each quotient can
have its own pencil invertible off finitely many points. The only dimensions
needed initially in degree q are those of H^q(P₁) and H^(q+1)(P₀).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

open scoped Stacks.StandardDerivedModel

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 480000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf

attribute [local instance] ModuleCat.hasLimitsOfSize ModuleCat.hasColimitsOfSize
attribute [local instance high] Stacks.Cech.Refinement.sectionCommRing
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal
attribute [local instance] Stacks.Cohomology.abelianModules
  Stacks.Cohomology.enoughInjectivesModules Stacks.Cohomology.additiveEvaluation
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {V : TopCat.{0}} [ChartedSpace CPlane V]

variable {P : ℕ → _root_.Modules (holoSpace V)}

/-- The second pencil has zero-dimensional sections. -/
def PointCuts (P : ℕ → _root_.Modules (holoSpace V)) : Prop :=
  ∃ S : TwistPencil P, ∀ (z : Option ℂ) (n : ℕ), IsoOffFinite (S.direction z n)

/-- Both conditions concern morphisms of sheaves and their supports. -/
def SurfaceCuts (P : ℕ → _root_.Modules (holoSpace V)) : Prop :=
  ∃ S : TwistPencil P, ∀ z : Option ℂ, ∃ T : PencilQuotient P (S.direction z), PointCuts T.Q

variable [CompactSpace V] [T2Space V]

theorem pointCuts_finite (h : PointCuts P) (q : ℕ) (hq : 0 < q)
    (h₀ : FiniteDimensional ℂ (twistH q P 0)) :
    ∀ n : ℕ, FiniteDimensional ℂ (twistH q P n) := by
  obtain ⟨S,hs⟩ := h
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    letI := ih
    exact Module.Finite.of_surjective _ (onto_of_isoOffFinite (hs none n) q hq)

theorem pointCuts_vanish (h : PointCuts P) (q : ℕ) (hq : 0 < q)
    (h₀ : FiniteDimensional ℂ (twistH q P 0)) :
    ∃ m : ℕ, ∀ n, m ≤ n → Subsingleton (twistH q P n) := by
  have hf := pointCuts_finite h q hq h₀
  obtain ⟨S,hs⟩ := h
  apply S.cohomology_vanish q hf
  intro z
  exact ⟨0,fun n _ => onto_of_isoOffFinite (hs z n) q hq⟩

theorem surfaceCuts_finite_tail (S : TwistPencil P)
    (T : PencilQuotient P (S.direction none)) (ht : PointCuts T.Q)
    (q : ℕ) (hq : 0 < q) (h₁ : FiniteDimensional ℂ (twistH q P 1))
    (h₀ : FiniteDimensional ℂ (twistH (q+1) P 0)) :
    ∀ n : ℕ, FiniteDimensional ℂ (twistH q P (n+1)) := by
  have hQ : FiniteDimensional ℂ (twistH q T.Q 0) :=
    finite_quotient_cohomology (V := V) (T.exactSeq 0) q h₁ h₀
  have hf := pointCuts_finite ht q hq hQ
  intro n
  induction n with
  | zero => exact h₁
  | succ n ih =>
    exact finite_middle_cohomology (V := V) (T.exactSeq (n+1)) q ih (hf (n+1))

theorem surfaceCuts_vanish (h : SurfaceCuts P) (q : ℕ) (hq : 0 < q)
    (h₁ : FiniteDimensional ℂ (twistH q P 1))
    (h₀ : FiniteDimensional ℂ (twistH (q+1) P 0)) :
    ∃ m : ℕ, ∀ n, m ≤ n → Subsingleton (twistH q P n) := by
  obtain ⟨S,hs⟩ := h
  obtain ⟨T,ht⟩ := hs none
  have hf := surfaceCuts_finite_tail S T ht q hq h₁ h₀
  let R : TwistPencil (V := V) (fun n => P (n+1)) :=
    { a := fun n => S.a (n+1)
      b := fun n => S.b (n+1)
      comm := fun n => S.comm (n+1) }
  have ho (z : Option ℂ) : ∃ m : ℕ, ∀ n, m ≤ n →
      Function.Surjective (twistMap (P := fun i => P (i+1)) q (R.direction z) n) := by
    obtain ⟨Z,hz⟩ := hs z
    have hZ : FiniteDimensional ℂ (twistH q Z.Q 0) :=
      finite_quotient_cohomology (V := V) (Z.exactSeq 0) q h₁ h₀
    obtain ⟨m,hm⟩ := pointCuts_vanish hz q hq hZ
    refine ⟨m,fun n hn => ?_⟩
    have e : R.direction z n = S.direction z (n+1) := by cases z <;> rfl
    change Function.Surjective (((analyticH (V := V) q).map (R.direction z n)).hom)
    rw [e]
    exact onto_of_quotient_vanish (V := V) (Z.exactSeq (n+1)) q (hm _ (by omega))
  obtain ⟨m,hm⟩ := R.cohomology_vanish q hf ho
  refine ⟨m+1,fun n hn => ?_⟩
  cases n with
  | zero => omega
  | succ n => exact hm n (by omega)

theorem analytic_powers_of_cuts (h : SurfaceCuts P)
    (h₁ : FiniteDimensional ℂ (twistH 1 P 1))
    (h₂ : FiniteDimensional ℂ (twistH 2 P 1))
    (h₀ : FiniteDimensional ℂ (twistH 2 P 0))
    (h₃ : Subsingleton (twistH 3 P 0)) : AnalyticPowerVanishing P := by
  letI : Subsingleton (twistH 3 P 0) := h₃
  letI : Finite (twistH 3 P 0) := Finite.of_subsingleton
  obtain ⟨a,ha⟩ := surfaceCuts_vanish h 1 (by decide) h₁ h₀
  obtain ⟨b,hb⟩ := surfaceCuts_vanish h 2 (by decide) h₂ Module.Finite.of_finite
  refine ⟨max a b,fun n hn q hq hq' => ?_⟩
  apply ModuleCat.isZero_iff_subsingleton.mpr
  rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
  · exact ha n (by omega)
  · exact hb n (by omega)

end QHD.StacksBridge.Analytification
