import QHD.ChartDifferentials
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # The residue point and embedding dimension of the special fibre

Evaluation at zero on the first affine chart gives a retraction of K → A.
Its kernel is the maximal ideal, so the numerical input about the
cotangent space can be stated independently of the retraction.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.Cohomology.FormalFunctions

universe u v

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech
open QHD.Deformation.RationalHomology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000

variable {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}

/-- Evaluate a function from the base at the origin of the first chart.
Only compatibility with the coefficient field is needed. -/
def EmbeddedLine.basePoint (L : EmbeddedLine (algebraMap K A) f) : A →ₐ[K] K := by
  let r := LineCoordinates.restrict K (le_top : LineCoordinates.chart K 0 ≤ ⊤)
  let e := LineCoordinates.poly K 0
  let φ := L.j.appTop.hom.comp (baseRingHom A f)
  refine { toRingHom := (pLine_evalRing K 0).comp (r.comp φ), commutes' := ?_ }
  intro c
  have hc : r (φ (algebraMap K A c)) = LineCoordinates.scalar K (LineCoordinates.chart K 0) c :=
    congrArg r (RingHom.congr_fun L.scalars c).symm
  change Polynomial.eval (0 : K) (e.symm (r (φ (algebraMap K A c)))) = c
  rw [hc,← LineCoordinates.poly_C]
  change Polynomial.eval (0 : K) (e.symm (e (Polynomial.C c))) = c
  rw [RingEquiv.symm_apply_apply,Polynomial.eval_C]

variable [IsLocalRing A]

theorem point_ideal_eq_maximal (q : A →ₐ[K] K) :
    Point.ideal q = IsLocalRing.maximalIdeal A :=
  IsLocalRing.ker_eq_maximalIdeal q.toRingHom fun c => ⟨algebraMap K A c,q.commutes c⟩

/-- The coefficient map induces the residue-field identification. -/
theorem residue_bijective_of_point (q : A →ₐ[K] K) :
    Function.Bijective (algebraMap K (IsLocalRing.ResidueField A)) := by
  refine ⟨(algebraMap K (IsLocalRing.ResidueField A)).injective,?_⟩
  intro y
  obtain ⟨x,rfl⟩ := IsLocalRing.residue_surjective (R := A) y
  refine ⟨q x,?_⟩
  change IsLocalRing.residue A (algebraMap K A (q x)) = IsLocalRing.residue A x
  rw [← sub_eq_zero,← map_sub,IsLocalRing.residue_eq_zero_iff,← point_ideal_eq_maximal q]
  change q (algebraMap K A (q x) - x) = 0
  rw [map_sub,q.commutes]
  exact sub_self _

theorem cotangent_finrank_of_point [IsNoetherianRing A] (q : A →ₐ[K] K) :
    Module.finrank K (Point.ideal q).Cotangent = (IsLocalRing.maximalIdeal A).spanFinrank := by
  letI : IsScalarTower K (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) :=
    IsScalarTower.of_algebraMap_smul fun c w => by
      rw [IsScalarTower.algebraMap_apply K A (IsLocalRing.ResidueField A),
        IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A),
        IsScalarTower.algebraMap_smul A]
  have h := Module.finrank_mul_finrank K (IsLocalRing.ResidueField A)
    (IsLocalRing.CotangentSpace A)
  rw [Module.finrank_of_bijective_algebraMap (residue_bijective_of_point q),one_mul] at h
  rw [point_ideal_eq_maximal q,IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  exact h.symm

/-- Alternative source of the embedding-dimension bound when the input
is already specified to be a singular surface. -/
theorem embedding_dimension_of_singular_surface [IsNoetherianRing A]
    (dim : 2 ≤ ringKrullDim A) (sing : ¬ IsRegularLocalRing A) :
    3 ≤ (IsLocalRing.maximalIdeal A).spanFinrank := by
  by_contra! h
  have h₂ : (IsLocalRing.maximalIdeal A).spanFinrank ≤ 2 := by omega
  apply sing
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hcast : ((IsLocalRing.maximalIdeal A).spanFinrank : ℕ∞) ≤ 2 := by exact_mod_cast h₂
  exact le_trans (WithBot.coe_le_coe.mpr hcast) dim

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    [CharZero K] {B : Type u} [CommRing B] [Algebra K B] {π : B →ₐ[K] A}
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

/-- The parameter determines t. The initial vertex of the computation
selects a line. No choice of a residue point or Noetherian instances
on the total and special rings is required from the caller. -/
theorem no_qhd_fundamental_cycle_of_flat_parameter
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (i : ι) (steps : List ι) (test : M.runLaufer (basisCycle i) steps = some (-2))
    {R : Type u} [CommRing R] [IsDomain R] [Algebra R B] [Module.Flat R B]
    [Algebra.EssFiniteType K B] (s : R) (hs : s ≠ 0) (onto : Function.Surjective π)
    (cut : RingHom.ker π.toRingHom = Ideal.span {algebraMap R B s})
    (sing : 3 ≤ (IsLocalRing.maximalIdeal A).spanFinrank)
    (coords : LocalCoordinates K (algebraMap R B s))
    (U : FamilyComparison onto (algebraMap R B s) ι f (structureModule X)
      (tangentSheaf (resolutionOver (algebraMap K A) f)) Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI : IsNoetherianRing B := Algebra.EssFiniteType.isNoetherianRing K B
  letI : IsNoetherianRing A := isNoetherianRing_of_surjective B A π.toRingHom onto
  let q := (C i).basePoint
  let P : FibreData π (algebraMap R B s) R :=
    { parameter := s
      nonzero := hs
      image := rfl
      onto := onto
      cut := cut
      point := q
      singular := by rw [cotangent_finrank_of_point q]; exact sing
      coordinates := coords }
  exact no_qhd_fundamental_cycle_of_projective_resolution b a proj iso H nodes i steps test P U disk

end QHD.StacksBridge
