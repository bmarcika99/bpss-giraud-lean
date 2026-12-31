import QHD.StacksBridge.SurfaceRRIndex
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatShortExactSequence
import StacksFrontier.AlgebraicGeometry.CoherentSubquotients.Abelian
import StacksFrontier.AlgebraicGeometry.FullSupport.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Support.Functoriality
import StacksFrontier.AlgebraicGeometry.TwistedSheaf.PushforwardTwist
import StacksFrontier.Topology.Dimension.Krull
import StacksFrontier.Topology.Dimension.NowhereDense

/-! # The Euler difference on sheaves supported in dimension at most one

We use coherent dévissage (Stacks 01YG). On an integral closed subscheme
a nonzero quasi-coherent ideal has full support, so the subscheme is
a curve or a point. The projection formula transports the calculation
back to the ambient scheme. No smoothness of the curves is needed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000

variable {K : Type u} [Field K] {X Y : Scheme.{u}}

section

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

theorem supp_outer {S : ShortComplex X.Modules} (hS : S.ShortExact) :
    _root_.SheafOfModules.supp S.X₁ ⊆ _root_.SheafOfModules.supp S.X₂ ∧
    _root_.SheafOfModules.supp S.X₃ ⊆ _root_.SheafOfModules.supp S.X₂ := by
  constructor
  · rintro x ⟨a, ha⟩
    obtain ⟨α, _, hα, _, _⟩ := Stacks.SheafOfModules.FlatShortExact.stalkShortExact
      (X := X.toRingedSpace) S hS x
    exact ⟨α a, fun h => ha (hα (h.trans (map_zero α).symm))⟩
  · rintro x ⟨b, hb⟩
    obtain ⟨_, β, _, _, hβ⟩ := Stacks.SheafOfModules.FlatShortExact.stalkShortExact
      (X := X.toRingedSpace) S hS x
    obtain ⟨a, hab⟩ := hβ b
    exact ⟨a, fun h => hb (hab.symm.trans
      ((congrArg (fun z => β z) h).trans (map_zero β)))⟩

end

theorem dim_empty {T : Set X} (h : T = ∅) : topologicalKrullDim T ≤ 0 := by
  letI : IsEmpty (IrreducibleCloseds T) := ⟨fun Z => by
    obtain ⟨x, _⟩ := Z.isIrreducible.nonempty
    exact (h ▸ x.property : (x : X) ∈ (∅ : Set X))⟩
  have he : topologicalKrullDim T = ⊥ := Order.krullDim_eq_bot
  exact he.le.trans bot_le

theorem cokernel_exact {A B : X.Modules} (φ : A ⟶ B) (hm : Mono φ) :
    (ShortComplex.cokernelSequence φ).ShortExact where
  exact := ShortComplex.cokernelSequence_exact φ
  mono_f := hm
  epi_g := by dsimp [ShortComplex.cokernelSequence]; infer_instance

variable (p : X ⟶ Spec (.of K)) [IsProper p]
  (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

section

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

set_option maxHeartbeats 8000000 in
theorem defect_cokernel {A B : X.Modules} (φ : A ⟶ B) (hm : Mono φ)
    (hA : A.IsCoherent) (hB : B.IsCoherent) (hC : (cokernel φ).IsCoherent) :
    defect p E B = defect p E A + defect p E (cokernel φ) := by
  have hS : (ShortComplex.cokernelSequence φ).ShortExact :=
    cokernel_exact (X := X) φ hm
  have h := @defect_add K _ X p _ E _ (ShortComplex.cokernelSequence φ) hS hA hB hC
  exact h

end

/-- The determinant in the Euler difference restricts along the closed
immersion by the exterior-power base-change isomorphism. -/
theorem defect_push (i : Y ⟶ X) [IsClosedImmersion i] (G : Y.Modules)
    (hG : G.IsCoherent) (hP : ((Scheme.Modules.pushforward i).obj G).IsCoherent) :
    defect p E ((Scheme.Modules.pushforward i).obj G) =
      defect (i ≫ p) ((Scheme.Modules.pullback i).obj E) G := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian Y := isLocallyNoetherian_of_isClosedImmersion i
  letI := det_rank E
  letI := isFiniteLocallyFreeOfRank_pullback i E 2
  letI := isFiniteLocallyFreeOfRank_pullback i (det E) 1
  letI := det_rank ((Scheme.Modules.pullback i).obj E)
  have he := coherent (i ≫ p) ((Scheme.Modules.pullback i).obj E) 2
  have hd := coherent (i ≫ p) ((Scheme.Modules.pullback i).obj (det E)) 1
  have hd' := coherent (i ≫ p) (det ((Scheme.Modules.pullback i).obj E)) 1
  have a : chi p (tensor ((Scheme.Modules.pushforward i).obj G) E) =
      chi (i ≫ p) (tensor G ((Scheme.Modules.pullback i).obj E)) :=
    eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion K i p G E
      hG (coherent p E 2) hP he
  have b : chi p ((Scheme.Modules.pushforward i).obj G) = chi (i ≫ p) G :=
    eulerCharacteristic_pushforward_of_isClosedImmersion K i p G hG hP
  have c : chi p (tensor ((Scheme.Modules.pushforward i).obj G) (det E)) =
      chi (i ≫ p) (tensor G ((Scheme.Modules.pullback i).obj (det E))) :=
    eulerCharacteristic_tensorSheaf_pushforward_of_isClosedImmersion K i p G (det E)
      hG (coherent p (det E) 1) hP hd
  have d := chi_iso (i ≫ p) (tensor_coherent hG hd) (tensor_coherent hG hd')
    (Stacks.Tag01VSPullbackTensor.tensorSheafMapIso (Iso.refl G)
      (Scheme.Modules.exteriorPowerPullbackIso i E (2 : ℤ)))
  unfold defect
  rw [a, b, c, d]

/-- The virtual class E − O − det E pairs trivially with every coherent
sheaf supported in dimension at most one on a proper scheme. -/
theorem defect_of_dim_support_le_one (F : X.Modules) (hF : F.IsCoherent)
    (hd : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 1) :
    defect p E F = 0 := by
  letI : IsNoetherian X :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K p
  refine Stacks.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent X
    (fun G => G.IsCoherent →
      topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 1 → defect p E G = 0)
    ?_ ?_ ?_ F hF hF hd
  · intro hG _
    have hz : IsZero (⊤_ X.Modules) := IsTerminal.isZero terminalIsTerminal
    exact defect_zero_dim p E _ hG
      (dim_empty (X := X) (_root_.SheafOfModules.supp_eq_empty_of_isZero hz))
  · intro S hS h₁ h₂ h₃ ih₁ ih₃ _ hdim
    obtain ⟨s₁, s₃⟩ := supp_outer hS
    rw [defect_add p E hS h₁ h₂ h₃,
      ih₁ h₁ ((topologicalKrullDim_le_of_subset s₁).trans hdim),
      ih₃ h₃ ((topologicalKrullDim_le_of_subset s₃).trans hdim), add_zero]
  · intro Z i hi hz I hI hP hdim
    letI : IsLocallyNoetherian Z := isLocallyNoetherian_of_isClosedImmersion i
    have hm : Mono I.ι := _root_.SheafOfModules.Submodule.instMonoι I
    have hc : I.toSheafOfModules.IsCoherent :=
      @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono Z _
        (unit Z) I.toSheafOfModules (unit_coherent (i ≫ p)) hI I.ι hm
    letI := isFiniteLocallyFreeOfRank_pullback i E 2
    rw [defect_push p E i I.toSheafOfModules hc hP]
    rw [topologicalKrullDim_supp_pushforward_of_isClosedImmersion i I.toSheafOfModules] at hdim
    rcases Stacks.AlgebraicGeometry.Tag01YHFullSupport.supp_eq_empty_or_eq_univ I hI with h | h
    · exact defect_zero_dim (i ≫ p) ((Scheme.Modules.pullback i).obj E) _ hc
        (dim_empty (X := Z) h)
    · rw [h, topologicalKrullDim_univ] at hdim
      exact defect_integral (i ≫ p) ((Scheme.Modules.pullback i).obj E) hdim _ hc

end QHD.StacksBridge.SurfaceRR
