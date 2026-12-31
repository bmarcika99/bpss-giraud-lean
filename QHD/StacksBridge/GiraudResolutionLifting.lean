import QHD.ResolutionFamily
import QHD.StacksBridge.GiraudTangentOverlap
import QHD.StacksBridge.ABCLogarithmicBound

/-! # Unique lifting of derivations on an ABC resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.AlgebraicGeometry.CoherenceCriteria
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice QHD.Log
open OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 650000

attribute [local instance] normalSum_qc CartierConfiguration.logLine_coherent

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {K A : Type u} [Field K] [CharZero K] [CommRing A]
    [baseAlg : Algebra K A] [IsDomain A] [IsLocalRing A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {E : ι → X.IdealSheafData} {V : Cover X}

/-- All three assertions use the same pullback of base functions. -/
def Lifts (K : Type u) [Field K] [baseAlg : Algebra K A] (f : X ⟶ Spec (.of A)) : Prop :=
  Function.Injective (baseRingHom A f) ∧ Fractions (baseRingHom A f) ∧
  (∀ s t : Γ(tangent K f,⊤),
    (∀ a, act K f ⊤ s (pull f ⊤ a) = act K f ⊤ t (pull f ⊤ a)) → s = t) ∧
  ∀ D : Derivation K A A, ∃ t : Γ(tangent K f,⊤),
    ∀ a, act K f ⊤ t (pull f ⊤ a) = pull f ⊤ (D a)

theorem top_fractions [IsIntegral X] (U : X.Opens) [Nonempty U]
    (inj : Function.Injective (pull f U)) (frac : Fractions (pull f U)) :
    Function.Injective (baseRingHom A f) ∧ Fractions (baseRingHom A f) := by
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  let l := (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom
  have faithful : Function.Injective l := by
    intro x y he
    apply generic_injective (X := X) ⊤
    exact (generic_res (X := X) (le_top : U ≤ ⊤) x).symm.trans
      ((congrArg (generic X U) he).trans (generic_res (X := X) (le_top : U ≤ ⊤) y))
  refine ⟨fun _ _ h => inj (congrArg l h),?_⟩
  intro z
  obtain ⟨a,b,hb,ha⟩ := frac (l z)
  refine ⟨a,b,fun e => hb ((congrArg l e).trans (map_zero l)),faithful ?_⟩
  rw [map_mul]
  exact ha

/-- Assemble the scaled chart argument using the frames already constructed
for the logarithmic cohomology bound. No lifting data are supplied here. -/
theorem of_frames [IsIntegral X] [IsNoetherianRing A] [IsProper f]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]
    {H : Type w} [Field H] [Algebra K H] {D : TangentCharts C E M V}
    (G : LineFrameGeometry D H) (r : ExceptionalFamily f E)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M) : Lifts K f := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI := Tangent.cotangent_qc (resolutionOver (algebraMap K A) f)
  letI : (tangent K f).IsCoherent := Tangent.coherent (resolutionOver (algebraMap K A) f)
  letI : (tangent K f).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  letI : Algebra K Γ(X,V.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,V.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Algebra K Γ(X,V.over) := sectionAlgebra (algebraMap K A) f V.over
  let N := D.ambient.equations G.snc
  letI : N.presentation.logSheaf.IsCoherent := N.log_coherent
  let invK := Tangent.canonical_inv (resolutionOver (algebraMap K A) f)
  letI : (D.divisors.logLine invK).IsCoherent := D.divisors.logLine_coherent invK
  let normal : NormalAdjunction D.ambient G.snc H := Classical.choice G.toDifferential.adjunction
  let F := normal.lines.axis.frames
  let B : F.Axes := normal.lines.axis.axes b a
  obtain ⟨hd,hs⟩ := abc_diagonal_bounds b a
  let i := Classical.choose hs
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Nonempty V.V := ⟨⟨center D i,(second_centers D).mem i⟩⟩
  letI : Nonempty V.over := ⟨centerPoint D i⟩
  letI : Algebra K Γ(X,F.cover.opens.U) := sectionAlgebra (algebraMap K A) f V.U
  letI : Algebra K Γ(X,F.cover.opens.V) := sectionAlgebra (algebraMap K A) f V.V
  letI : Nonempty F.cover.opens.over := ⟨centerPoint D i⟩
  letI : IsNoetherianRing Γ(X,V.U) := IsLocallyNoetherian.component_noetherian (firstOpen V)
  letI : IsNoetherianRing Γ(X,V.V) := IsLocallyNoetherian.component_noetherian (secondOpen V)
  have nzl (j : ι) : (D.onU j).x ≠ 0 :=
    Crossings.equation_ne_zero D.divisors D.ambient.first j ((first_centers D).isPrime j)
  have nzr (j : ι) : (D.onV j).x ≠ 0 :=
    Crossings.equation_ne_zero D.divisors D.ambient.second j ((second_centers D).isPrime j)
  let O := commonOpen f V
  let eqs : ∀ j, ComponentEquation E j O := fun j => (D.onV j).restrictTo (V := O) V.r
  have nzo (j : ι) : (eqs j).x ≠ 0 := by
    intro h
    apply nzr j
    apply generic_injective (X := X) V.V
    rw [map_zero,← generic_res (X := X) V.r (D.onV j).x]
    exact (congrArg (generic X V.over) h).trans (map_zero _)
  have fl := chart_fractions (K := K) r iso (firstOpen V) D.onU nzl
  have fr := chart_fractions (K := K) r iso (secondOpen V) D.onV nzr
  have fo := chart_fractions (K := K) r iso O eqs nzo
  have top := top_fractions V.U (chart_injective (K := K) r iso (firstOpen V) D.onU nzl) fl
  refine ⟨top.1,top.2,fun _ _ h => faithful_on_cover V fl fr h,?_⟩
  intro δ
  obtain ⟨⟨d,h⟩,⟨e,k'⟩⟩ := lift_pair (U := N.left) (V := N.right)
    (M.cutConnected_of_connected (b.realized_connected a)) hd hs a.simple fl fr
    N.left_snc N.right_snc nzl nzr B.right.axis B.marks δ
    (chart_initial r iso (firstOpen V) D.onU nzl δ)
    (chart_initial r iso (secondOpen V) D.onV nzr δ)
    (overlap (F := F.cover) B.overlap (sectionAlgebra_overBase (algebraMap K A) f V.U)
      (sectionAlgebra_overBase (algebraMap K A) f V.V) fo δ)
  obtain ⟨s,hds⟩ := (act_bijective K f V.affineU).2 d
  obtain ⟨t,het⟩ := (act_bijective K f V.affineV).2 e
  apply glue_lifts V O.property fo δ s t
  · intro z
    rw [hds,h.2]
    simp [equationProduct]
  · intro z
    rw [het,k'.2]
    simp [equationProduct]

/-- Every base derivation lifts uniquely through the actual local resolution. -/
theorem abc_lifts [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical) :
    Lifts K f := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  obtain ⟨Y,V,⟨D⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 := D.cotangent_rank_two r
  letI : Algebra K X.functionField := fieldAlgebra (algebraMap K A) f
  let P := PluricanonicalGeometry.of_resolution b a D nodes
    ((resolution_rational_iff_cartier r H.configuration).mp rat)
  exact of_frames (P.toDivisorial r (abc_diagonal_bounds b a).1).toLineFrame r iso b a

end QHD.StacksBridge.TangentLift
