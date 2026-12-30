import QHD.StacksBridge.FiniteTrace
import QHD.StacksBridge.PencilCoordinates
import QHD.StacksBridge.ForestEquations

/-! # Constructing the standard affine charts of a rational Cartier tree

Only the parametrizations may change. The resolution, ideal sheaves,
intersection matrix and labels are fixed. Both affines retain all
crossings before the component equations are constructed.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical OpenCech OpenCech.CartierTrace

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι] {M : Intersection ι}
    {K A : Type u} [Field K] [Infinite K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    [IsLocalRing A] [IsNoetherianRing A] [IsProper f]

theorem exists_line_opens_cartier (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X),
      CartierConfiguration Y' E M ∧ LineOpens Y' E V ∧ ContainsCrossings E V.V := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨B,hb,_,c,d,ne,⟨P⟩⟩ := exists_trace_cover r D neg conn rat 0
  obtain ⟨V,hl,hr,hu,hv⟩ := P.affine_cover r D hb
  choose Y' hker h₀ h₁ using fun i => adapt_line (Y i) (ne i) (hl i) (hr i)
  exact ⟨Y',V,change_parameters D Y' hker,⟨h₀,h₁,hu⟩,hv⟩

theorem exists_tangent_charts_cartier (r : ExceptionalFamily f E)
    (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X), Nonempty (TangentCharts Y' E M V) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨Y',V,D',o,hv⟩ := exists_line_opens_cartier r D neg conn rat
  have left := IntrinsicIntersection.affine_intersections r D neg simple V
    (CodimOne.firstOpen V) o.finite
  have right := IntrinsicIntersection.affine_intersections r D neg simple V
    (CodimOne.secondOpen V) hv
  exact ⟨Y',TangentCharts.exists_of_forest D' r o forest left right⟩

omit [Infinite K] in
theorem exists_line_opens_cartier_of_enoughScalars
    (many : QHD.GoodCharacteristic.EnoughScalars K ((Fintype.card ι)^2+1))
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X),
      CartierConfiguration Y' E M ∧ LineOpens Y' E V ∧ ContainsCrossings E V.V := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨B,hb,_,c,d,ne,⟨P⟩⟩ := exists_trace_cover_of_enoughScalars many r D neg conn rat simple 0
  obtain ⟨V,hl,hr,hu,hv⟩ := P.affine_cover r D hb
  choose Y' hker h₀ h₁ using fun i => adapt_line (Y i) (ne i) (hl i) (hr i)
  exact ⟨Y',V,change_parameters D Y' hker,⟨h₀,h₁,hu⟩,hv⟩

omit [Infinite K] in
theorem exists_tangent_charts_cartier_of_enoughScalars
    (many : QHD.GoodCharacteristic.EnoughScalars K ((Fintype.card ι)^2+1))
    (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) (conn : M.CutConnected) (rat : M.RationalNumerical)
    (simple : ∀ i j, M.Adjacent i j → M.offWeight i j = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent) :
    ∃ (Y' : ι → EmbeddedLine ρ f) (V : Cover X), Nonempty (TangentCharts Y' E M V) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  obtain ⟨Y',V,D',o,hv⟩ := exists_line_opens_cartier_of_enoughScalars many r D neg conn rat simple
  have left := IntrinsicIntersection.affine_intersections r D neg simple V
    (CodimOne.firstOpen V) o.finite
  have right := IntrinsicIntersection.affine_intersections r D neg simple V
    (CodimOne.secondOpen V) hv
  exact ⟨Y',TangentCharts.exists_of_forest D' r o forest left right⟩

end QHD.StacksBridge
