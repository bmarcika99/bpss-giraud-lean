import QHD.StacksBridge.DivisorialCartier
import QHD.StacksBridge.LineFrames

/-! # The scalar cover of the resolution

The affine embeddings are all germs at the same point. The two
restriction identities and the inclusions of ordinary places follow
from the actual inclusions of opens.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.CodimOne
open QHD.Numerical QHD.Log QHD.Log.Divisorial

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens}
    [IsProper f] [IsIntegral X] [Algebra ℚ K] [CharZero K] [Algebra K X.functionField]
    {d : PowerData K X.functionField M} {B : ParameterAtlas d}

variable {D : TangentCharts Y E M V} {h : Coefficients ρ f}

variable [IsLocallyNoetherian X] [(structureModule X).IsCoherent]

def scalarChart [Nonempty U.val] (snc : D.transverse)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (Z : Centered D h B) (C : Centers E (center D) U)
    (l : V.over ≤ U.val) (G : ∀ i, ComponentEquation E i U) :
    ScalarChart ρ f E B U where
  ringData := ringData snc normal Z C l G
  constants := constants h U.val
  exceptional i := (at_center D h C i).localValues _ (Z.branch i)
  ordinary := ordinary_values (E := E) (h := h) (B := B) (U := U)

theorem scalarCover (snc : D.transverse)
    (normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x))
    (i : ι) (Z : Centered D h B) : Nonempty (ScalarCover D B) := by
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Nonempty V.V := ⟨⟨center D i,(second_centers D).mem i⟩⟩
  letI : Nonempty V.over := ⟨centerPoint D i⟩
  let eqs : ∀ k, ComponentEquation E k (commonOpen f V) :=
    fun k => (D.onU k).restrictTo (V := commonOpen f V) V.l
  exact ⟨{
    left := scalarChart snc normal Z (first_centers D) V.l D.onU
    right := scalarChart snc normal Z (second_centers D) V.r D.onV
    overlap := ringData snc normal Z (common_centers D) le_rfl eqs
    left_res := generic_res V.l
    right_res := generic_res V.r
    other := Or.inl (places_mono (E := E) (h := h) (B := B)
      (W := commonOpen f V) (U := firstOpen V) V.l)
    ordinary := covers_ordinary Z }⟩

end QHD.StacksBridge.OpenCech.CodimOne
