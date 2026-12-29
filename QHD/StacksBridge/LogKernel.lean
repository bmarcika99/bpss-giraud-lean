import QHD.StacksBridge.AffineExactness
import QHD.StacksBridge.NormalBundle

/-! # The kernel of the normal derivative

Construct the sum of the pushed-forward normal lines on X. A pair of
compatible affine maps to this sum gives one morphism of sheaves.
Surjectivity is checked on the affine charts. Its kernel is the sheaf
used in the cohomology bound. The interpretation of the local maps as
normal derivatives still requires a geometric construction. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.ModuleStalkSpecialization

universe u v

namespace QHD.StacksBridge
open QHD.Numerical

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {T N : X.Modules}

open scoped ZeroObject in
def normalList (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) : List ι → X.Modules
  | [] => 0
  | i :: l => (Y i).push (M.entry i i) ⊞ normalList Y M l

abbrev normalSum (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) :=
  normalList Y M (Finset.univ : Finset ι).toList

theorem normalList_layers (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) (l : List ι) :
    NormalLayers Y M l (normalList Y M l) := by
  induction l with
  | nil => exact .empty _ (isZero_zero X.Modules)
  | cons i l ih =>
    let P := (Y i).push (M.entry i i)
    let Q := normalList Y M l
    exact .step i l (P ⊞ Q) Q
      ⟨biprod.inl,biprod.snd,biprod.inl_snd (X := P) (Y := Q),
        (ShortComplex.Splitting.ofHasBinaryBiproduct P Q).shortExact⟩ ih

namespace OpenCech

theorem Cover.epi_of_onto (C : Cover X) [T.IsQuasicoherent] [N.IsQuasicoherent]
    (β : T ⟶ N) (l : Function.Surjective (β.app C.U)) (r : Function.Surjective (β.app C.V)) :
    Epi β := by
  have loc (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
      (e : Function.Surjective (β.app U)) : Function.Surjective (ExactSections.onGerms β x) := by
    letI := sectionsStalkModule T hx
    letI := sectionsStalkModule N hx
    letI := isLocalizedModule_germₗ T hU hx
    letI := isLocalizedModule_germₗ N hU hx
    change Function.Surjective (ExactSections.stalkOver β hx)
    rw [ExactSections.localized β hU hx]
    exact IsLocalizedModule.map_surjective (hU.primeIdealOf ⟨x,hx⟩).asIdeal.primeCompl
      (germₗ T hx) (germₗ N hx) (ExactSections.onRing β U) e
  let γ : (T : _root_.SheafOfModules.{u} X.ringCatSheaf) ⟶ N := β
  apply (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap γ).mpr
  intro x
  have hx : x ∈ C.U ∨ x ∈ C.V := by
    change x ∈ C.U ⊔ C.V
    rw [C.covers]
    trivial
  exact hx.elim (fun h => loc _ C.affineU x h l) (fun h => loc _ C.affineV x h r)

/-- Affine maps can be supplied on a different cover from the one
used to calculate the cohomology of the logarithmic sheaf. -/
structure NormalPresentation (Y : ι → EmbeddedLine ρ f) (M : Intersection ι)
    (T : X.Modules) where
  opens : Cover X
  affineOver : IsAffineOpen (opens.U ⊓ opens.V)
  left : Γ(T,opens.U) →ₗ[Γ(X,opens.U)] Γ(normalSum Y M,opens.U)
  right : Γ(T,opens.V) →ₗ[Γ(X,opens.V)] Γ(normalSum Y M,opens.V)
  overlap : Γ(T,opens.U ⊓ opens.V) →ₗ[Γ(X,opens.U ⊓ opens.V)]
    Γ(normalSum Y M,opens.U ⊓ opens.V)
  left_res : ∀ x, res (normalSum Y M) (inf_le_left : opens.U ⊓ opens.V ≤ opens.U) (left x) =
    overlap (res T inf_le_left x)
  right_res : ∀ x, res (normalSum Y M) (inf_le_right : opens.U ⊓ opens.V ≤ opens.V) (right x) =
    overlap (res T inf_le_right x)
  left_onto : Function.Surjective left
  right_onto : Function.Surjective right

namespace NormalPresentation

variable [T.IsQuasicoherent] [(normalSum Y M).IsQuasicoherent]
    (D : NormalPresentation Y M T)

theorem exists_map : ∃ β : T ⟶ normalSum Y M, (∀ x, β.app D.opens.U x = D.left x) ∧
    (∀ y, β.app D.opens.V y = D.right y) :=
  D.opens.descend_arrow D.affineOver D.left D.right D.overlap D.left_res D.right_res

def derivative : T ⟶ normalSum Y M := Classical.choose D.exists_map

theorem on_left (x : Γ(T,D.opens.U)) : D.derivative.app D.opens.U x = D.left x :=
  (Classical.choose_spec D.exists_map).1 x

theorem on_right (x : Γ(T,D.opens.V)) : D.derivative.app D.opens.V x = D.right x :=
  (Classical.choose_spec D.exists_map).2 x

theorem derivative_epi : Epi D.derivative := by
  apply D.opens.epi_of_onto
  · intro y
    obtain ⟨x,hx⟩ := D.left_onto y
    exact ⟨x,(D.on_left x).trans hx⟩
  · intro y
    obtain ⟨x,hx⟩ := D.right_onto y
    exact ⟨x,(D.on_right x).trans hx⟩

abbrev logSheaf : X.Modules := kernel D.derivative

def restriction : TangentRestriction Y M D.logSheaf T (normalSum Y M) where
  seq := ⟨kernel.ι D.derivative,D.derivative,kernel.condition _,
    ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact D.derivative)
      (inferInstanceAs (CategoryTheory.Mono (kernel.ι D.derivative))) D.derivative_epi⟩
  layers := normalList_layers Y M _

end NormalPresentation
end OpenCech
end QHD.StacksBridge

#print axioms QHD.StacksBridge.normalList_layers
#print axioms QHD.StacksBridge.OpenCech.NormalPresentation.derivative_epi
#print axioms QHD.StacksBridge.OpenCech.NormalPresentation.restriction
