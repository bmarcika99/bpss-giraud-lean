import QHD.StacksBridge.ZeroNormalization
import QHD.Geometry.CoreFields

/-! # Restriction data for the Giraud comparison

These three interfaces concern actual restrictions of sections. They do
not require a logarithmic connection or a characteristic-zero terminal
comparison. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
variable {A K : Type u} [CommRing A] [Field K] {X : Scheme.{u}}
variable (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
variable (M : Intersection ι) (O S L : X.Modules)

/-- The restriction of a global logarithmic field is detected by its
Euler coefficients on the internal edges. -/
def CoreCoordinates : Prop :=
  ∀ x : fieldH ρ f 0 (twisted E S 0), ∃ a : ι → ι → K,
    CoreMatching M a ∧ ((∀ i j, CoreEdge M i j → a i j = 0) →
      restriction ρ f E S 0 M.innerCycle x = 0)

def UnitSection : Prop :=
  ∀ i, ∃ x : fieldH ρ f 0 (twisted E O 0), restriction ρ f E O 0 (basisCycle i) x ≠ 0

def ZeroCharts (t : ComponentSequences E O S L) : Prop :=
  ∀ z, M.IsAnticanonical z →
    ∃ Z : ZeroCoordinates M z K (zeroSections ρ f E M z S),
      Nonempty (ZeroNormalization ρ f t M z Z)

end QHD.StacksBridge
