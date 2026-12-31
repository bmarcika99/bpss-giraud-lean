import QHD.StacksBridge.AnalyticPencilSurface

/-! # Constructing the quotient pencils upstairs

Test the two section maps on the powers themselves. At a point where
the first section is a unit the two quotient stalks are zero. At a
point where the second is a unit it induces an isomorphism of quotient
stalks. Neither case requires smoothness of the first section's divisor.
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

section Quotients

variable {R : Type} [Ring R]
  {A B C A' B' C' : ModuleCat.{0} R}
  {i : A ⟶ B} {p : B ⟶ C} {w : i ≫ p = 0}
  {i' : A' ⟶ B'} {p' : B' ⟶ C'} {w' : i' ≫ p' = 0}

theorem iso_on_quotients (h : (ShortComplex.mk i p w).ShortExact)
    (h' : (ShortComplex.mk i' p' w').ShortExact) (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (left : i ≫ b = a ≫ i') (right : p ≫ c = b ≫ p')
    (ha : IsIso a) (hb : IsIso b) : IsIso c := by
  letI : IsIso a := ha
  letI : IsIso b := hb
  have sp := (ModuleCat.epi_iff_surjective p).mp h.epi_g
  have sp' := (ModuleCat.epi_iff_surjective p').mp h'.epi_g
  have ex : Function.Exact i'.hom p'.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp h'.exact
  have hc (x : B) : c (p x) = p' (b x) := ConcreteCategory.congr_hom right x
  apply (ConcreteCategory.isIso_iff_bijective c).mpr
  constructor
  · have hin : ∀ x : C, c x = 0 → x = 0 := by
      intro x hx
      obtain ⟨y,rfl⟩ := sp x
      obtain ⟨z,hz⟩ := (ex (b y)).mp ((hc y).symm.trans hx)
      obtain ⟨t,rfl⟩ := (ConcreteCategory.bijective_of_isIso a).2 z
      have hy : i t = y := (ConcreteCategory.bijective_of_isIso b).1
        ((ConcreteCategory.congr_hom left t).trans hz)
      rw [← hy]
      exact ConcreteCategory.congr_hom w t
    intro x y he
    apply sub_eq_zero.mp
    apply hin
    change c.hom (x - y) = 0
    rw [map_sub]
    exact sub_eq_zero.mpr he
  · intro y
    obtain ⟨z,rfl⟩ := sp' y
    obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso b).2 z
    exact ⟨p x,hc x⟩

end Quotients

variable {V : TopCat.{0}} [ChartedSpace CPlane V] {P : ℕ → _root_.Modules (holoSpace V)}

abbrev SectionSequence (P : ℕ → _root_.Modules (holoSpace V)) :=
  ∀ n : ℕ, P n ⟶ P (n+1)

def SectionCommutes (s a : SectionSequence P) : Prop :=
  ∀ n, s n ≫ a (n+1) = a n ≫ s (n+1)

variable (s : SectionSequence P) (S : TwistPencil P)
  (ha : SectionCommutes s S.a) (hb : SectionCommutes s S.b)

abbrev cutPowers (s : SectionSequence P) (n : ℕ) := cokernel (s n)

def cutMap (a : SectionSequence P) (h : SectionCommutes s a) :
    SectionSequence (cutPowers s) :=
  fun n => cokernel.desc (s n) (a (n+1) ≫ cokernel.π (s (n+1))) (by
    rw [← Category.assoc, h n, Category.assoc, cokernel.condition, comp_zero])

theorem cutMap_fac (a : SectionSequence P) (h : SectionCommutes s a) (n : ℕ) :
    cokernel.π (s n) ≫ cutMap s a h n = a (n+1) ≫ cokernel.π (s (n+1)) :=
  cokernel.π_desc _ _ _

def cutPencil (ha : SectionCommutes s S.a) (hb : SectionCommutes s S.b) :
    TwistPencil (cutPowers s) where
  a := cutMap s S.a ha
  b := cutMap s S.b hb
  comm n := by
    apply (cancel_epi (cokernel.π (s n))).mp
    rw [← Category.assoc, cutMap_fac, Category.assoc, cutMap_fac,
      ← Category.assoc, S.comm (n+1), Category.assoc]
    rw [← Category.assoc (cokernel.π (s n)), cutMap_fac, Category.assoc, cutMap_fac]

include ha hb in
theorem direction_fac (z : Option ℂ) (n : ℕ) :
    cokernel.π (s n) ≫ (cutPencil s S ha hb).direction z n =
      S.direction z (n+1) ≫ cokernel.π (s (n+1)) := by
  cases z with
  | none => exact cutMap_fac s S.a ha n
  | some z =>
    let m := scalarOnModules (holoStructure V) (holoScalarMap V) z
    let r := cokernel.π (s (n+1))
    have e : r ≫ scalarOnModule (holoStructure V) (holoScalarMap V) z
          (cutPowers s (n+1)) =
        scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1+1)) ≫ r := by
      exact m.naturality r
    change cokernel.π (s n) ≫
      (cutMap s S.b hb n - cutMap s S.a ha n ≫
        scalarOnModule (holoStructure V) (holoScalarMap V) z (cutPowers s (n+1))) =
      (S.b (n+1) - S.a (n+1) ≫
        scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1+1))) ≫ r
    rw [Preadditive.comp_sub, Preadditive.sub_comp, cutMap_fac, ← Category.assoc,
      cutMap_fac, Category.assoc, e, Category.assoc]
    rfl

theorem direction_commutes (z : Option ℂ) (ha : SectionCommutes s S.a)
    (hb : SectionCommutes s S.b) : SectionCommutes s (S.direction z) := by
  intro n
  cases z with
  | none => exact ha n
  | some z =>
    let m := scalarOnModules (holoStructure V) (holoScalarMap V) z
    have e : s (n+1) ≫
          scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1+1)) =
        scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1)) ≫ s (n+1) := by
      exact m.naturality (s (n+1))
    change s n ≫
        (S.b (n+1) - S.a (n+1) ≫
          scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1+1))) =
      (S.b n - S.a n ≫
        scalarOnModule (holoStructure V) (holoScalarMap V) z (P (n+1))) ≫ s (n+1)
    rw [Preadditive.comp_sub, Preadditive.sub_comp, hb n, ← Category.assoc, ha n,
      Category.assoc, e, Category.assoc]
    rfl

def InvertibleSequenceAt (s : SectionSequence P) (x : V) : Prop :=
  ∀ n, IsIso ((analyticStalk x).map (s n))

def FiniteCommonZeros (s a : SectionSequence P) : Prop :=
  ∃ E : Set V, E.Finite ∧ ∀ x : V, x ∉ E → InvertibleSequenceAt s x ∨ InvertibleSequenceAt a x

theorem stalk_quotient_sequence (hs : ∀ n, CategoryTheory.Mono (s n)) (x : V) (n : ℕ) :
    ((ShortComplex.cokernelSequence (s n)).map (analyticStalk x)).ShortExact := by
  letI := hs n
  exact (AlgebraicGeometry.SheafOfModules.shortExact_iff_stalkFunctor_map_shortExact
    (X := V) (ShortComplex.cokernelSequence (s n))).mp
    (ShortComplex.shortExact_mk_cokernel_π (s n)) x

include ha hb in
theorem cut_direction_iso (hs : ∀ n, CategoryTheory.Mono (s n)) (z : Option ℂ)
    (h : FiniteCommonZeros s (S.direction z)) (n : ℕ) :
    IsoOffFinite ((cutPencil s S ha hb).direction z n) := by
  obtain ⟨E,hE,hgood⟩ := h
  refine ⟨E,hE,fun x hx => ?_⟩
  let D := analyticStalk x
  have h₀ := stalk_quotient_sequence s hs x n
  have h₁ := stalk_quotient_sequence s hs x (n+1)
  rcases hgood x hx with hi | hi
  · exact (h₀.isIso_f_iff.mp (hi n)).isIso (h₁.isIso_f_iff.mp (hi (n+1))) _
  · let a := S.direction z
    let c := (cutPencil s S ha hb).direction z n
    have left : D.map (s n) ≫ D.map (a (n+1)) = D.map (a n) ≫ D.map (s (n+1)) := by
      rw [← D.map_comp, ← D.map_comp]
      exact congrArg D.map (direction_commutes s S z ha hb n)
    have right : D.map (cokernel.π (s n)) ≫ D.map c =
        D.map (a (n+1)) ≫ D.map (cokernel.π (s (n+1))) := by
      rw [← D.map_comp, ← D.map_comp]
      exact congrArg D.map (direction_fac s S ha hb z n)
    exact iso_on_quotients (i := D.map (s n)) (p := D.map (cokernel.π (s n)))
      (i' := D.map (s (n+1))) (p' := D.map (cokernel.π (s (n+1))))
      h₀ h₁ _ _ (D.map c) left right (hi n) (hi (n+1))

/-- The second pencil is chosen on the surface for each direction
of the first. Its common zero set with that direction may vary. -/
def SectionCuts (P : ℕ → _root_.Modules (holoSpace V)) : Prop :=
  ∃ A : TwistPencil P, ∀ z : Option ℂ,
    (∀ n, CategoryTheory.Mono (A.direction z n)) ∧ ∃ B : TwistPencil P,
      SectionCommutes (A.direction z) B.a ∧ SectionCommutes (A.direction z) B.b ∧
        ∀ w : Option ℂ, FiniteCommonZeros (A.direction z) (B.direction w)

theorem surfaceCuts_of_sectionCuts (h : SectionCuts P) : SurfaceCuts P := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A, fun z => ?_⟩
  obtain ⟨hs,B,h₁,h₂,hfin⟩ := hA z
  let u := A.direction z
  let T : PencilQuotient P u :=
    { Q := cutPowers u
      p := fun n => cokernel.π (u n)
      w := fun n => cokernel.condition (u n)
      exactSeq := fun n => by
        letI : CategoryTheory.Mono (u n) := hs n
        exact ShortComplex.shortExact_mk_cokernel_π (u n) }
  exact ⟨T,cutPencil u B h₁ h₂,fun w => cut_direction_iso u B h₁ h₂ hs w (hfin w)⟩

end QHD.StacksBridge.Analytification
