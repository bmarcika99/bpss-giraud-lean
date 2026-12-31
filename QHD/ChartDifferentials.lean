import QHD.CartierTraceFamily
import QHD.StacksBridge.ChartDifferentials

/-! # The projective-resolution obstruction with derived cotangent rank -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra K A] {X : Scheme.{u}}
    {f : X ⟶ Spec (.of A)} [IsLocalRing A] [IsNoetherianRing A]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

/-- The regular parameters on the exceptional charts give a cotangent
frame. The resolution need only be essentially of finite type over K. -/
theorem resolution_cotangent_rank_two [Infinite K] [Algebra.EssFiniteType K A]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (rat : M.RationalNumerical) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  have r := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r H.configuration
  obtain ⟨C',V,⟨G⟩⟩ := exists_resolution_charts_cartier b a r H.configuration rat
  exact G.cotangent_rank_two r

variable [Algebra ℚ K] [CharZero K]
    {B : Type u} [CommRing B] [Algebra K B] {π : B →ₐ[K] A} {t : B}
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]
    {R : Type u} [CommRing R] [IsDomain R]
    [Algebra R B] [Module.Flat R B] [IsNoetherianRing B] [Algebra.EssFiniteType K B]

/-- Essential finite type descends to the special fibre via the given quotient. -/
theorem no_qhd_rational_graph_of_projective_resolution
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : Algebra.EssFiniteType K A := Algebra.EssFiniteType.of_surjective π P.onto
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    resolution_cotangent_rank_two b a proj iso H rat
  exact no_qhd_rational_graph_of_full_exceptional_divisor b a proj iso H nodes rat P U disk

theorem no_qhd_fundamental_cycle_of_projective_resolution
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  exact no_qhd_rational_graph_of_projective_resolution b a proj iso H nodes
    ((M.rational_iff_runLaufer hc test).mpr rfl) P U disk

end QHD.StacksBridge
