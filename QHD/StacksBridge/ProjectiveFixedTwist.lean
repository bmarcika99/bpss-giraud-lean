import QHD.StacksBridge.EmbeddingGenerators
import QHD.StacksBridge.NoetherTwists
import StacksFrontier.AlgebraicGeometry.ProductFamilyRatio.Basic
import StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.Basic
import StacksFrontier.AlgebraicGeometry.AmplePullbackPart1.TensorPowerTensor
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective

/-! # A fixed twist of a projective polarization, over an affine base

The product-family lemmas below are adapted from AxiomMath/Stacks (Apache-2.0),
StacksFrontier/AlgebraicGeometry/VeryAmpleFixedTwist/Basic.lean, using only
its affine chart argument. We need one positive power, not the general
relative very-ampleness/gluing theorem. No derived duality is used.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open Stacks.Ample Stacks.ProjectiveFromSections Stacks.AmpleProjectiveImmersion
open Stacks.SectionProduct Stacks.TensorSectionNonvanishing Stacks.SectionsToProjectiveSpace
open Stacks.ProductFamilyTwist Stacks.ProductFamilyRatio Stacks.TwistPullbackPinned

universe u

namespace QHD.StacksBridge.Noether.FixedPolarization

open SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 600000

attribute [local instance] Stacks.SheafOfModules.monoidalCategoryPresheafOfModules
  Stacks.SheafOfModules.symmetricCategoryPresheafOfModules
  Stacks.SheafInternalHom.isMonoidal_localIso
  Stacks.SheafInternalHom.isLocalization_sheafify Stacks.SheafInternalHom.monoidalCategory
  Stacks.SheafInternalHom.sheafifyMonoidal Stacks.SheafInternalHom.braidedCategory
  Stacks.SheafInternalHom.schemeMonoidalCategory
  Stacks.SectionRingGeometric.schemeBraidedCategory
attribute [local instance] Stacks.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X S : Scheme.{u}}

def prodTensorFamily {F G H : X.Modules} (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ}
    (s : Fin (n + 1) → Γ(F, ⊤)) (t : Fin (m + 1) → Γ(G, ⊤)) :
    Fin (n * m + n + m + 1) → Γ(H, ⊤) :=
  (fun p => e.hom.app ⊤ (prodFamily s t p)) ∘ segreIndexEquiv n m

theorem generatesStalks_prodTensorFamily {F G H : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] [IsInvertibleModule X H] (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ}
    {s : Fin (n + 1) → Γ(F, ⊤)} {t : Fin (m + 1) → Γ(G, ⊤)} (hs : GeneratesStalks s)
    (ht : GeneratesStalks t) : GeneratesStalks (prodTensorFamily e s t) :=
  generatesStalks_comp_equiv (segreIndexEquiv n m)
    (generatesStalks_congr e (generatesStalks_prodFamily hs ht))

theorem prodTensorFamily_segreIdx {F G H : X.Modules} (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ}
    (s : Fin (n + 1) → Γ(F, ⊤)) (t : Fin (m + 1) → Γ(G, ⊤)) (α : Fin (n + 1))
    (β : Fin (m + 1)) :
    prodTensorFamily e s t (segreIdx n m α β) = e.hom.app ⊤ (prodFamily s t (α, β)) :=
  congrArg (fun p => e.hom.app ⊤ (prodFamily s t p)) (segreIndexEquiv_segreIdx n m α β)

theorem nvCover_prodTensorFamily_segreIdx {F G H : X.Modules} [IsInvertibleModule X H]
    (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ} (s : Fin (n + 1) → Γ(F, ⊤))
    (t : Fin (m + 1) → Γ(G, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    nvCover (prodTensorFamily e s t) (segreIdx n m α β) =
      nvCover (fun p => e.hom.app ⊤ (prodFamily s t p)) (α, β) :=
  congrArg (nvOpen H) (prodTensorFamily_segreIdx e s t α β)

theorem nvCover_prodTensorFamily_le_left {F G H : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] [IsInvertibleModule X H] (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ}
    (s : Fin (n + 1) → Γ(F, ⊤)) (t : Fin (m + 1) → Γ(G, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1)) :
    nvCover (prodTensorFamily e s t) (segreIdx n m α β) ≤ nvCover s α :=
  (nvCover_prodTensorFamily_segreIdx e s t α β).le.trans
    ((nvCover_congr_le e (prodFamily s t) (α, β)).trans (nvCover_prodFamily_le_left s t (α, β)))

theorem ratio_prodTensorFamily {F G H : X.Modules} [IsInvertibleModule X F]
    [IsInvertibleModule X G] [IsInvertibleModule X H] (e : (F ⊗ G : X.Modules) ≅ H) {n m : ℕ}
    (s : Fin (n + 1) → Γ(F, ⊤)) (t : Fin (m + 1) → Γ(G, ⊤)) (α : Fin (n + 1)) (β : Fin (m + 1))
    (α' : Fin (n + 1)) :
    ratio (prodTensorFamily e s t) (segreIdx n m α β) (segreIdx n m α' β) =
      resO (nvCover_prodTensorFamily_le_left e s t α β) (ratio s α α') := by
  have hle : nvCover (prodTensorFamily e s t) (segreIdx n m α β) ≤
      nvCover (fun p => e.hom.app ⊤ (prodFamily s t p)) (α, β) :=
    (nvCover_prodTensorFamily_segreIdx e s t α β).le
  have hQ := resO_ratio_smul (fun p => e.hom.app ⊤ (prodFamily s t p)) hle (α', β)
  rw [ratio_congr, ratio_prodFamily, Stacks.ChartImmersionFinish.resO_resO,
    Stacks.ChartImmersionFinish.resO_resO] at hQ
  refine (eq_div (prodTensorFamily e s t (segreIdx n m α β)) le_rfl ?_).symm
  have hres : ∀ a : Fin (n + 1),
      resT (nvCover (prodTensorFamily e s t) (segreIdx n m α β))
          (prodTensorFamily e s t (segreIdx n m a β)) =
        resT (nvCover (prodTensorFamily e s t) (segreIdx n m α β))
          (e.hom.app ⊤ (prodFamily s t (a, β))) :=
    fun a => congrArg _ (prodTensorFamily_segreIdx e s t a β)
  refine Eq.trans ?_ (Eq.trans hQ ?_)
  · exact congrArg (fun z => resO (nvCover_prodTensorFamily_le_left e s t α β) (ratio s α α') • z)
      (hres α)
  · exact (hres α').symm

/-- An immersion-pinned generating family for an arbitrary line bundle. -/
def FamilyImmersion (f : X ⟶ S) (M : X.Modules) [IsInvertibleModule X M] : Prop :=
  ∃ (n : ℕ) (s : Fin (n + 1) → Γ(M, ⊤)), GeneratesStalks s ∧
    ∀ p : X ⟶ projectiveSpaceOver n S,
      p ≫ pullback.fst (terminal.from S)
          (terminal.from (projectiveSpaceAtUniverse.{u} n)) = f →
        (∀ i, (nvCover s i).ι ≫ p ≫ projectiveSpaceOver.toIntegralAtUniverse n S =
          toProjectiveSpaceAtUniverse (chartRatio s i) (span_range_chartRatio s i)) →
        IsImmersion p

theorem familyImmersion_tensor (f : X ⟶ S) {F G H : X.Modules}
    [IsInvertibleModule X F] [IsInvertibleModule X G] [IsInvertibleModule X H]
    (e : (F ⊗ G : X.Modules) ≅ H) (hF : FamilyImmersion f F) {m : ℕ}
    {t : Fin (m + 1) → Γ(G, ⊤)} (ht : GeneratesStalks t) : FamilyImmersion f H := by
  obtain ⟨n, s, hs, himm⟩ := hF
  have hgen : GeneratesStalks (prodTensorFamily e s t) :=
    generatesStalks_prodTensorFamily e hs ht
  refine ⟨n * m + n + m, prodTensorFamily e s t, hgen, fun q hqf hqchart => ?_⟩
  obtain ⟨j, hjf, hjchart⟩ :=
    Stacks.ProjGlobalSectionsAppTop.exists_hom_projectiveSpaceOver_of_generatesStalks s hs f
  have hjimm : IsImmersion j := himm j hjf hjchart
  refine Stacks.ChartImmersionFinish.isImmersion_of_isImmersion_standardChart_subcover
    (prodTensorFamily e s t) hgen q hqchart
    (fun p : Fin (n + 1) × Fin (m + 1) => segreIdx n m p.1 p.2) ?_ ?_
  · intro x
    obtain ⟨k, hk⟩ := exists_mem_nvCover_of_generatesStalks _ hgen x
    exact ⟨segreIndexEquiv n m k, by simpa only [segreIdx_segreIndexEquiv] using hk⟩
  · rintro ⟨α, β⟩
    have hpre := Stacks.AmpleImmersionReduction.preimage_standardChart
      (prodTensorFamily e s t) hgen q hqchart (segreIdx n m α β)
    refine ⟨q.resLE (projectiveSpaceOver.standardChart (n * m + n + m) S (segreIdx n m α β))
      (nvCover (prodTensorFamily e s t) (segreIdx n m α β)) hpre.ge, ?_,
      Scheme.Hom.resLE_comp_ι _ _⟩
    have hcomp := resLE_comp_chartProj (prodTensorFamily e s t) s q hqf j hjf α β
      (hqchart (segreIdx n m α β)) (hjchart α) (nvCover_prodTensorFamily_le_left e s t α β)
      (ratio_prodTensorFamily e s t α β) hpre.ge
    have hcomp' : IsImmersion
        (q.resLE (projectiveSpaceOver.standardChart (n * m + n + m) S (segreIdx n m α β))
          (nvCover (prodTensorFamily e s t) (segreIdx n m α β)) hpre.ge ≫
            chartProj.{u} n m S α β) := by
      rw [hcomp]; infer_instance
    exact IsImmersion.of_comp _ (chartProj.{u} n m S α β)

def twistRearrangeIso (N L : X.Modules) [IsInvertibleModule X L] {a b c : ℤ} (h : a + b = c) :
    (tensorPowModule X L a ⊗ (N ⊗ tensorPowModule X L b) : X.Modules) ≅
      (N ⊗ tensorPowModule X L c : X.Modules) :=
  (α_ (tensorPowModule X L a) N (tensorPowModule X L b)).symm ≪≫
    (β_ (tensorPowModule X L a) N ⊗ᵢ Iso.refl (tensorPowModule X L b)) ≪≫
    α_ N (tensorPowModule X L a) (tensorPowModule X L b) ≪≫
    (Iso.refl N ⊗ᵢ Stacks.AmpleEventualGeneration.tensorPowAdd h)

/-- One high twist L^d ⊗ N admits a closed projective embedding, with its
actual hyperplane bundle. Only the affine part of Tag 0FVC is needed. -/
theorem fixed_twist_embedding [IsAffine S] (f : X ⟶ S) [IsProper f] (L N : X.Modules)
    [IsInvertibleModule X L] [IsInvertibleModule X N] (hL : IsAmple X L) :
    ∃ (d : ℕ), 1 ≤ d ∧ ∃ (n : ℕ) (j : X ⟶ projectiveSpaceOver n S),
      IsClosedImmersion j ∧ j ≫ (projectiveSpaceOver n S ↘ S) = f ∧
      Nonempty (tensor (tensorPowModule X L (d : ℤ)) N ≅
        (Scheme.Modules.pullback (integralProjection j)).obj (twistingSheafAtUniverse n)) := by
  obtain ⟨a, ha, hfam⟩ := exists_familyImmersionTwist_of_chartImmersion f L
    (Stacks.ChartImmersionFinish.chartImmersion f L) hL inferInstance
  obtain ⟨n₀, hn₀⟩ := Stacks.AmpleLocalGeneration.isEventuallyGloballyGenerated_of_isAmple L hL N
    (Stacks.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule N)
    (Stacks.AmpleEventualGeneration.isFiniteType_of_isInvertibleModule N)
  obtain ⟨σ, hσ⟩ := hn₀ (max 0 n₀) (le_max_right _ _)
  obtain ⟨m, t, ht⟩ := Stacks.StalkwiseGeneration.exists_generatesStalks_of_isFinGen
    (⟨σ, hσ⟩ : Stacks.AmpleEventualGeneration.IsFinGen
      (N ⊗ tensorPowModule X L (max 0 n₀)))
  let d : ℕ := (a + max 0 n₀).toNat
  have hb : (0 : ℤ) ≤ max 0 n₀ := le_max_left _ _
  have hd : a + max 0 n₀ = (d : ℤ) := by dsimp [d]; omega
  have hdpos : 1 ≤ d := by omega
  have hF : FamilyImmersion f (tensorPowModule X L a) := hfam
  have hG := familyImmersion_tensor f (twistRearrangeIso N L hd) hF ht
  obtain ⟨n, s, hs, himm⟩ := hG
  obtain ⟨j, hj, hchart⟩ :=
    Stacks.ProjGlobalSectionsAppTop.exists_hom_projectiveSpaceOver_of_generatesStalks s hs f
  letI : IsImmersion j := himm j hj hchart
  have hj' : j ≫ (projectiveSpaceOver n S ↘ S) = f := hj
  letI : IsProper (projectiveSpaceOver n S ↘ S) := isProper_projectiveSpaceOver n S
  letI : IsProper (j ≫ (projectiveSpaceOver n S ↘ S)) := hj'.symm ▸ (inferInstance : IsProper f)
  letI : IsProper j := IsProper.of_comp j (projectiveSpaceOver n S ↘ S)
  have hclosed : IsClosedImmersion j := by
    first
    | exact IsClosedImmersion.of_isPreimmersion j j.isClosedMap.isClosed_range
    | exact AlgebraicGeometry.isClosedImmersion_of_isImmersion_of_isProper j
  obtain ⟨e⟩ := Stacks.TwistPullbackPinned.nonempty_iso_pullback_twistingSheafAtUniverse
    s (integralProjection j) (isOpenCover_nvCover_of_generatesStalks s hs) hchart
  let T := tensorPowModule X L (d : ℤ)
  refine ⟨d, hdpos, n, j, hclosed, hj', ⟨?_⟩⟩
  exact (Stacks.AmplePullbackPart1.tensorIsoTensorModules X T N).symm ≪≫ (β_ T N) ≪≫ e

end QHD.StacksBridge.Noether.FixedPolarization
