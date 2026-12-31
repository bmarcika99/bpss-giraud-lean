import QHD.StacksBridge.SurfaceRRCurveDeterminant
import StacksFrontier.AlgebraicGeometry.CurveDegreeTensor.Devissage
import StacksFrontier.AlgebraicGeometry.CurveEulerBridge.Basic
import StacksFrontier.AlgebraicGeometry.Variety.EulerChar.AdditivityUnconditional

/-! # The rank-two Euler difference

For a rank-two bundle E, the virtual class E − O − det E has rank and
first Chern class zero. We calculate its Euler pairing without a Chern
character. The two base cases are sheaves with zero-dimensional support
and coherent sheaves on an integral curve (Stacks 0AYT, 0AYV and 0DJ5).
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {K : Type u} [Field K] {X : Scheme.{u}}

abbrev unit (X : Scheme.{u}) : X.Modules :=
  _root_.SheafOfModules.unit X.ringCatSheaf

abbrev tensor (F E : X.Modules) : X.Modules :=
  ((Stacks.SheafOfModules.Tensor.sheafTensor
    ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj F).obj E

abbrev det (E : X.Modules) : X.Modules :=
  Scheme.Modules.exteriorPower E (2 : ℤ)

/-- The defining sum of the Stacks Euler characteristic. Keeping its arguments
free of coherence proofs lets us use it in the predicate for dévissage. -/
def chi (p : X ⟶ Spec (.of K)) (F : X.Modules) : ℤ :=
  ∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank K (cohomologyOverField K p F n) : ℤ)

def defect (p : X ⟶ Spec (.of K)) (E F : X.Modules) : ℤ :=
  chi p (tensor F E) - chi p F - chi p (tensor F (det E))

theorem det_rank (E : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} (det E) 1 :=
  Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self E 2

theorem tensor_coherent {F E : X.Modules} (hF : F.IsCoherent) (hE : E.IsCoherent) :
    (tensor F E).IsCoherent :=
  @AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X.toRingedSpace F E hF hE

variable (p : X ⟶ Spec (.of K)) [IsProper p]

include p in
theorem coherent (E : X.Modules) (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E r] :
    E.IsCoherent :=
  Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_of_isFiniteLocallyFreeOfRank K p E r

include p in
theorem unit_coherent : (unit X).IsCoherent :=
  Stacks.AlgebraicGeometry.CurveEulerBridge.isCoherent_unit K p

theorem chi_iso {F G : X.Modules} (hF : F.IsCoherent) (hG : G.IsCoherent)
    (e : F ≅ G) : chi p F = chi p G :=
  @eulerCharacteristic_eq_of_iso K _ X p _ F G hF hG e

theorem chi_comm {F G : X.Modules} (hF : F.IsCoherent) (hG : G.IsCoherent) :
    chi p (tensor F G) = chi p (tensor G F) :=
  @eulerCharacteristic_tensorSheaf_comm K _ X p _ F G hF hG

theorem chi_unit_tensor {F : X.Modules} (hF : F.IsCoherent) :
    chi p (tensor (unit X) F) = chi p F :=
  eulerCharacteristic_unit_tensorSheaf K p F hF (unit_coherent p)

theorem chi_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    chi p S.X₂ = chi p S.X₁ + chi p S.X₃ :=
  @eulerCharacteristic_add_of_shortExact K _ X p _ S hS h₁ h₂ h₃

theorem chi_tensor_add (E : X.Modules) (r : ℕ)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E r]
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    chi p (tensor S.X₂ E) = chi p (tensor S.X₁ E) + chi p (tensor S.X₃ E) := by
  have hE := coherent p E r
  rw [chi_comm p h₁ hE, chi_comm p h₂ hE, chi_comm p h₃ hE]
  exact eulerCharacteristic_tensorSheaf_add_of_shortExact_of_isProper K p E r S hS
    h₁ h₂ h₃ (tensor_coherent hE h₁) (tensor_coherent hE h₂) (tensor_coherent hE h₃)

/-- Curve Riemann–Roch in the order of factors used for the Euler difference. -/
theorem curve_tensor [IsCurve K p] (hd : topologicalKrullDim X ≤ 1) (V : X.Modules)
    (n : ℕ) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} V n]
    (F : X.Modules) (hF : F.IsCoherent) :
    chi p (tensor F V) = (Scheme.Modules.fiberRank F (genericPoint X) : ℤ) *
      curveDegree K p hd V n + (n : ℤ) * chi p F := by
  rw [chi_comm p hF (coherent p V n)]
  obtain ⟨_, e⟩ :=
    @exists_eulerCharacteristic_tensorSheaf_eq_fiberRank_mul_curveDegree_add_of_h02O6
      K _ X p _ _ V n _
      (fun G _ _ _ _ hG j =>
        forall_finiteDimensional_cohomologyOverField_of_isProper K p G hG j)
      (fun j => forall_finiteDimensional_cohomologyOverField_of_isProper K p _
        (unit_coherent p) j)
      F hF
  exact e

variable (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

theorem defect_add {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent) :
    defect p E S.X₂ = defect p E S.X₁ + defect p E S.X₃ := by
  letI := det_rank E
  unfold defect
  rw [chi_tensor_add p E 2 hS h₁ h₂ h₃, chi_add p hS h₁ h₂ h₃,
    chi_tensor_add p (det E) 1 hS h₁ h₂ h₃]
  ring

theorem defect_unit :
    defect p E (unit X) = chi p E - chi p (unit X) - chi p (det E) := by
  letI := det_rank E
  unfold defect
  rw [chi_unit_tensor p (coherent p E 2), chi_unit_tensor p (coherent p (det E) 1)]

theorem defect_zero_dim (F : X.Modules) (hF : F.IsCoherent)
    (hd : topologicalKrullDim (_root_.SheafOfModules.supp F) ≤ 0) :
    defect p E F = 0 := by
  letI := det_rank E
  obtain ⟨_, a⟩ := @exists_eulerCharacteristic_tensorSheaf_eq_rank_mul X K _ p _ F hF hd E 2 _
  obtain ⟨_, b⟩ := @exists_eulerCharacteristic_tensorSheaf_eq_rank_mul X K _ p _ F hF hd
    (det E) 1 _
  change chi p (tensor F E) = ((2 : ℕ) : ℤ) * chi p F at a
  change chi p (tensor F (det E)) = ((1 : ℕ) : ℤ) * chi p F at b
  unfold defect
  rw [a, b]
  ring

theorem defect_integral [IsIntegral X] (hd : topologicalKrullDim X ≤ 1)
    (F : X.Modules) (hF : F.IsCoherent) : defect p E F = 0 := by
  by_cases h : topologicalKrullDim X = 1
  · letI : IsCurve K p := isCurve_of_topologicalKrullDim_eq_one K p h
    letI := det_rank E
    have d : curveDegree K p hd E 2 = curveDegree K p hd (det E) 1 :=
      CurveDeterminant.degree_det p hd E
    unfold defect
    rw [curve_tensor p hd E 2 F hF, curve_tensor p hd (det E) 1 F hF, d]
    ring
  · have h₀ := StacksTag09NX.le_zero_of_lt_one (lt_of_le_of_ne hd h)
    exact defect_zero_dim p E F hF
      (le_trans Topology.IsInducing.subtypeVal.topologicalKrullDim_le h₀)

end QHD.StacksBridge.SurfaceRR
