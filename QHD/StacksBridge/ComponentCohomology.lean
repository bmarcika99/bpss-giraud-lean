import QHD.StacksBridge.ResolutionCycles
import QHD.StacksBridge.ProjectiveLine
import QHD.Geometry.LogComparison

/-! All single-component inputs refer to F(-B) restricted to Eᵢ.
We identify the actual layer of a finite-cycle extension with this object
at the summed twist. There is no independent assumption for the successive
layers of nonreduced cycles. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
variable (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)

theorem ideal_basis (i : ι) : integralCycleIdeal E (basisCycle i) = E i := by
  have he := integralCycleIdeal_bump E 0 (fun _ => le_rfl) i
  change integralCycleIdeal E (bump 0 i) = _ at he
  rwa [bump_eq_add_basis, zero_add, integralCycleIdeal_zero, mul_one] at he

abbrev onComponent (F : X.Modules) (B : ICycle ι) (i : ι) :=
  onCycle E F B (basisCycle i)

/-- The input still needed from the geometry of the exceptional curves.
Both equivalences are over K. In particular these are stronger than
numerical assertions about finrank, which is zero in infinite dimension. -/
def ProjectiveLineRestrictions (M : Intersection ι) (F : X.Modules) (d : ICycle ι) : Prop :=
  ∀ B i, 0 ≤ B →
    Nonempty (fieldH ρ f 0 (onComponent E F B i) ≃ₗ[K] P1Coh K (d i - M.irow B i) 0) ∧
    Nonempty (fieldH ρ f 1 (onComponent E F B i) ≃ₗ[K] P1Coh K (d i - M.irow B i) 1)

def ComponentsFinite (F : X.Modules) : Prop :=
  ∀ B i, 0 ≤ B → finite01 ρ f (onComponent E F B i)

/-- The inclusions and projections of the geometric normal sequence. -/
structure NormalSequence (O S L : X.Modules) where
  normal : O ⟶ S
  tangent : S ⟶ L
  zero : normal ≫ tangent = 0
  exactness : (ShortComplex.mk normal tangent zero).ShortExact

abbrev ComponentSequences (O S L : X.Modules) :=
  ∀ B : ICycle ι, ∀ i : ι, 0 ≤ B →
    NormalSequence (onComponent E O B i) (onComponent E S B i) (onComponent E L B i)

variable {M : Intersection ι} {d : ICycle ι} {O S L F : X.Modules}

theorem components_finite_of_p1 (a : ProjectiveLineRestrictions ρ f E M F d) :
    ComponentsFinite ρ f E F := by
  intro B i hB
  obtain ⟨⟨e₀⟩,⟨e₁⟩⟩ := a B i hB
  exact ⟨((p1H0Basis K _).map e₀.symm).finiteDimensional_of_finite,
    ((p1H1Basis K _).map e₁.symm).finiteDimensional_of_finite⟩

theorem dimensions_of_p1 (a : ProjectiveLineRestrictions ρ f E M F d)
    {B : ICycle ι} (hB : 0 ≤ B) (i : ι) :
    (hDim ρ f 0 (onComponent E F B i) : ℤ) = max 0 (d i - M.irow B i + 1) ∧
    (hDim ρ f 1 (onComponent E F B i) : ℤ) = max 0 (-(d i - M.irow B i) - 1) := by
  obtain ⟨⟨e₀⟩,⟨e₁⟩⟩ := a B i hB
  unfold hDim
  rw [e₀.finrank_eq, e₁.finrank_eq]
  exact p1_dimensions K _

theorem components_finite_of_normal (a : ComponentsFinite ρ f E O)
    (c : ComponentsFinite ρ f E L) (t : ComponentSequences E O S L) :
    ComponentsFinite ρ f E S := by
  intro B i hB
  let s := t B i hB
  exact field_finite_middle ρ f (ShortComplex.mk s.normal s.tangent s.zero)
    s.exactness (a B i hB) (c B i hB)

section Layer
variable (F) [F.IsCoherent]

def summedTwistIso {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    cycleTwist (integralCycleIdeal E D) (twisted E F B) ≅ twisted E F (B + D) := by
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  unfold twisted
  rw [ideal_add_effective E hB hD]
  exact productTwistIso _ _ F

def layerIsoComponent {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) (i : ι) :
    layer E F B D i ≅ onComponent E F (B + D) i := by
  letI h₁ := twisted_qc E F B
  letI h₂ := twisted_qc E F (B + D)
  unfold onComponent onCycle
  rw [ideal_basis]
  let g := thickeningι (E i) 1
  let P := Scheme.Modules.pullback g
  let Q := Scheme.Modules.pushforward g
  exact componentLayerIsoPushforward (E i) (integralCycleIdeal E D) (twisted E F B) ≪≫
    Q.mapIso (P.mapIso (summedTwistIso E F hB hD)) ≪≫
    (quotientIsoThickeningPushforward (E i) 1 (twisted E F (B + D))).symm

theorem layers_finite_of_components (a : ComponentsFinite ρ f E F) :
    LayersFinite ρ f E F := by
  intro B D i hB hD
  obtain ⟨h₀,h₁⟩ := a (B+D) i (add_nonneg hB hD)
  let e := layerIsoComponent E F hB hD i
  exact ⟨Module.Finite.equiv (fieldEquiv ρ f 0 e).symm,
    Module.Finite.equiv (fieldEquiv ρ f 1 e).symm⟩

end Layer

section Resolution
variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f] (r : ExceptionalFamily f E)
include r

theorem dimensions_line [F.IsCoherent] (a : ProjectiveLineRestrictions ρ f E M F d) :
    (dimensions ρ f E F).Line M d := by
  intro B D i hB hD
  have hf := layers_finite_of_components ρ f E F (components_finite_of_p1 ρ f E a)
  obtain ⟨e,u,w⟩ := block_dimensions ρ f E F r hf hB hD i
  let j := layerIsoComponent E F hB hD i
  obtain ⟨h₀,h₁⟩ := dimensions_of_p1 ρ f E a (add_nonneg hB hD) i
  have ha : M.irow (B+D) i = M.irow B i + M.irow D i := by
    simp [Intersection.irow, mul_add, Finset.sum_add_distrib]
  have he : d i - M.irow (B+D) i = d i - M.irow B i - M.irow D i := by omega
  rw [he] at h₀ h₁
  rw [← hDim_iso ρ f 0 j] at h₀
  rw [← hDim_iso ρ f 1 j] at h₁
  have hχ : fieldEuler ρ f (layer E F B D i) = d i - M.irow B i - M.irow D i + 1 := by
    unfold fieldEuler
    rw [h₀,h₁]
    omega
  rw [hχ] at e
  unfold CycleDimensions.Step
  change fieldEuler ρ f (onCycle E F B (bump D i)) =
      fieldEuler ρ f (onCycle E F B D) + (d i - M.irow B i - M.irow D i) + 1 ∧
    (hDim ρ f 0 (onCycle E F B (bump D i)) : ℤ) ≤ hDim ρ f 0 (onCycle E F B D) +
      max 0 (d i - M.irow B i - M.irow D i + 1) ∧
    (hDim ρ f 1 (onCycle E F B (bump D i)) : ℤ) ≤ hDim ρ f 1 (onCycle E F B D) +
      max 0 (-(d i - M.irow B i - M.irow D i) - 1)
  exact ⟨by omega, by omega, by omega⟩

/-- Giraud's formula for the actual H¹ groups on X. The assumption
on each component specifies its restriction, in degrees zero and one. -/
theorem resolution_giraud [F.IsCoherent] (a : ProjectiveLineRestrictions ρ f E M F d)
    (hr : M.RationalNumerical) {b : RCycle ι} (hb : ∀ i, M.row b i = (d i : ℚ))
    {W : ICycle ι} (hw : M.LeastFeasible b W) (heff : 0 ≤ W) :
    (hDim ρ f 1 (twisted E F W) : ℤ) = 0 ∧
    2 * (hDim ρ f 1 F : ℤ) = -M.eulerTwice d W := by
  have hf := layers_finite_of_components ρ f E F (components_finite_of_p1 ρ f E a)
  have hg := CycleDimensions.giraud (dimensions_valid ρ f E F r hf)
    (dimensions_line ρ f E r a) hr hb hw heff
  rw [dimensions_origin] at hg
  exact hg

theorem chi_bump [F.IsCoherent] (a : ComponentsFinite ρ f E F)
    {B D : ICycle ι} (hB : 0 ≤ B) (hD : 0 ≤ D) (i : ι) :
    (dimensions ρ f E F).chi B (bump D i) =
      fieldEuler ρ f (onComponent E F (B+D) i) + (dimensions ρ f E F).chi B D := by
  have e := (block_dimensions ρ f E F r (layers_finite_of_components ρ f E F a) hB hD i).1
  have hj : fieldEuler ρ f (layer E F B D i) = fieldEuler ρ f (onComponent E F (B+D) i) := by
    unfold fieldEuler
    rw [hDim_iso ρ f 0 (layerIsoComponent E F hB hD i),
      hDim_iso ρ f 1 (layerIsoComponent E F hB hD i)]
  rw [hj] at e
  exact e

theorem normal_euler [O.IsCoherent] (a : ComponentsFinite ρ f E O)
    (c : ComponentsFinite ρ f E L) (t : ComponentSequences E O S L)
    {B : ICycle ι} (hB : 0 ≤ B) (i : ι) :
    fieldEuler ρ f (onComponent E S B i) =
      fieldEuler ρ f (onComponent E O B i) + fieldEuler ρ f (onComponent E L B i) := by
  let s := t B i hB
  let T := ShortComplex.mk s.normal s.tangent s.zero
  have hsurj : Function.Surjective (fieldMap ρ f 1 T.g) := by
    letI := twisted_qc E O B
    letI : (onComponent E O B i).IsQuasicoherent := by
      unfold onComponent onCycle
      infer_instance
    exact cycle_cohomology_surjective_of_isZero f T s.exactness 1
      (isZero_cohomology_two_le_of_projective f r.proj r.closed (onComponent E O B i) 2 le_rfl)
  exact (field_dimensions ρ f T s.exactness (a B i hB)
    (components_finite_of_normal ρ f E a c t B i hB) (c B i hB) hsurj).1

theorem dimensions_additive [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]
    (a : ComponentsFinite ρ f E O) (c : ComponentsFinite ρ f E L)
    (t : ComponentSequences E O S L) :
    CycleDimensions.AdditiveEuler (dimensions ρ f E S) (dimensions ρ f E L)
      (dimensions ρ f E O) := by
  intro B D hB hD
  have b := components_finite_of_normal ρ f E a c t
  refine induction_by_bumps (fun C => (dimensions ρ f E S).chi B C =
      (dimensions ρ f E L).chi B C + (dimensions ρ f E O).chi B C) ?_ ?_ D hD
  · have z (G : X.Modules) [G.IsCoherent] : (dimensions ρ f E G).chi B 0 = 0 := by
      obtain ⟨h₀,h₁⟩ := (finite01_zero ρ f (onCycle_empty E G B)).2
      change (hDim ρ f 0 (onCycle E G B 0) : ℤ) - hDim ρ f 1 (onCycle E G B 0) = 0
      rw [h₀,h₁] <;> simp
    rw [z S, z L, z O, add_zero]
  · intro C i hC ih
    rw [chi_bump ρ f E r b hB hC i, chi_bump ρ f E r c hB hC i,
      chi_bump ρ f E r a hB hC i, normal_euler ρ f E r a c t (add_nonneg hB hC) i, ih]
    abel

end Resolution

end QHD.StacksBridge

#print axioms QHD.StacksBridge.layerIsoComponent
#print axioms QHD.StacksBridge.dimensions_line
#print axioms QHD.StacksBridge.resolution_giraud
#print axioms QHD.StacksBridge.dimensions_additive
