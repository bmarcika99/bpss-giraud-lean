import QHD.StacksBridge.AnalyticPoleDifferences
import QHD.StacksBridge.OpenSectionsBasic
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! # The quotient of the direct image by the regular subsheaf

The quotient is taken in sheaves of modules. Local representatives over
affines exist by vanishing for the regular kernel. Their differences are
regular on every overlap, including the principal opens used to clear
denominators. This rules out global sections of the quotient.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison
open QHD.StacksBridge.OpenCech (res res_res app_res exact_app lift_affine)

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000
attribute [local implicit_reducible] AlgebraicGeometry.Scheme.Modules
  Stacks.SheafOfModules.Tensor.ringSheaf
attribute [local instance high]
  CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat_diagonal
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_addCommGrpCat_diagonal

variable {Y : Scheme.{0}} {F G Q : Y.Modules}

theorem mono_of_section_injections (i : F ⟶ G)
    (hi : ∀ U : Y.Opens, Function.Injective (i.app U)) : CategoryTheory.Mono i := by
  constructor
  intro Z a b e
  apply Scheme.Modules.hom_ext
  intro U
  apply ConcreteCategory.hom_ext
  intro z
  exact hi U (congrArg (fun m : Z ⟶ G => m.app U z) e)

theorem difference_of_lifts (i : F ⟶ G) (π : G ⟶ Q) (w : i ≫ π = 0)
    (ex : (ShortComplex.mk i π w).ShortExact) (q : Γ(Q,⊤))
    {U T W : Y.Opens} {a : Γ(G,U)} {b : Γ(G,T)}
    (ha : π.app U a = res Q le_top q) (hb : π.app T b = res Q le_top q)
    (j : W ≤ U) (k : W ≤ T) :
    ∃ z : Γ(F,W), i.app W z = res G j a - res G k b := by
  apply (exact_app ex W (res G j a - res G k b)).mp
  change π.app W (res G j a - res G k b) = 0
  refine (map_sub (π.app W).hom _ _).trans ?_
  change π.app W (res G j a) - π.app W (res G k b) = 0
  rw [app_res, app_res, ha, hb]
  exact sub_eq_zero.mpr ((QHD.StacksBridge.OpenCech.res_res Q j le_top q).trans
    (QHD.StacksBridge.OpenCech.res_res Q k le_top q).symm)

variable {V : TopCat.{0}} [ChartedSpace CPlane V]
  {M : _root_.Modules (holoSpace V)}
  (f : holoSpace V ⟶ Y.toRingedSpace) (φ : F ⟶ directBundle f M) {n : ℕ}

theorem quotient_section_zero
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : BundleFrames f φ n) (hp : AlgebraizesPoles f)
    (π : directBundle f M ⟶ Q) (w : φ ≫ π = 0)
    (ex : (ShortComplex.mk φ π w).ShortExact) (q : Γ(Q,⊤)) : q = 0 := by
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n := hF
  letI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{0,0,0} F :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree F n
  letI : F.IsQuasicoherent :=
    Stacks.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree F
  have lift (U : Y.Opens) (hU : IsAffineOpen U) :
      ∃ a : Γ(directBundle f M,U), π.app U a = res Q le_top q :=
    lift_affine ex hU (res Q le_top q)
  apply TopCat.Presheaf.IsSheaf.section_ext Q.isSheaf
  intro x _
  obtain ⟨U, hU, hx, s, hs⟩ := affine_regularFrame hF x
  obtain ⟨a, ha⟩ := lift U hU
  have reg : ∃ z : Γ(F,U), φ.app U z = a := by
    apply regular_of_local_differences f φ h hp hU s hs a
    intro y
    obtain ⟨T, hT, hy, t, ht⟩ := affine_regularFrame hF y
    obtain ⟨b, hb⟩ := lift T hT
    exact ⟨T, hT, hy, t, b, ht, fun d j =>
      difference_of_lifts φ π w ex q ha hb j (Y.basicOpen_le d)⟩
  refine ⟨U, le_top, hx, ?_⟩
  change res Q (le_top : U ≤ ⊤) q = res Q (le_top : U ≤ ⊤) 0
  have hz : π.app U a = 0 := (exact_app ex U a).mpr reg
  exact ha.symm.trans (hz.trans (map_zero (res Q (le_top : U ≤ ⊤)).hom).symm)

theorem comparison_cokernel_sections
    (hF : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{0,0,0} F n)
    (h : BundleFrames f φ n)
    (hf : ∀ U : Y.Opens, Function.Injective (holomorphicValue f U))
    (hp : AlgebraizesPoles f) :
    CategoryTheory.Mono φ ∧ Subsingleton Γ(cokernel (C := Y.Modules) φ,⊤) := by
  letI : CategoryTheory.Mono φ :=
    mono_of_section_injections φ (bundle_injective f φ hF h hf)
  have ex := ShortComplex.shortExact_mk_cokernel_π (C := Y.Modules) φ
  have hz := quotient_section_zero f φ hF h hp (cokernel.π φ) (cokernel.condition φ) ex
  exact ⟨inferInstance, ⟨fun a b => (hz a).trans (hz b).symm⟩⟩

end QHD.StacksBridge.Analytification
