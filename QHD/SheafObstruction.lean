import QHD.SheafResolution
import QHD.Deformation.FlatParameter
import QHD.StacksBridge.SurfaceReplacement

/-! # The obstruction for the normal kernel and a flat family

This is a conditional theorem. The local coordinate and compactification
hypotheses are listed in the argument types. In particular there is no
claim here that every analytic smoothing gives these algebraic data. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {O S L T : X.Modules}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {H : Type w'} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ} {Y : ι → EmbeddedLine ρ f}
open QHD.Deformation.RationalHomology

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K A] [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B}

/-- Input at the local ring of the total space. The regularity of t
and nontriviality of the lifting quotient follow from these data. -/
structure FibreData (π : B →ₐ[K] A) (t : B) (R : Type u) [CommRing R] [Algebra R B] where
  parameter : R
  nonzero : parameter ≠ 0
  image : t = algebraMap R B parameter
  onto : Function.Surjective π
  cut : RingHom.ker π.toRingHom = Ideal.span {t}
  point : A →ₐ[K] K
  singular : 3 ≤ Module.finrank K (Point.ideal point).Cotangent
  coordinates : LocalCoordinates K t

theorem FibreData.defect (P : FibreData π t R) : Nontrivial (liftingQuotient π t) :=
  nontrivial_lifting_of_flat P.parameter P.nonzero P.image P.onto P.cut P.point
    P.singular P.coordinates

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    [O.IsCoherent] [L.IsCoherent] [T.IsQuasicoherent]
    {C : ι → EmbeddedLine (algebraMap K A) f} [(normalSum C M).IsQuasicoherent]
    {J : Type w} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}

theorem sheaf_defect_bound (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation C M T)
    [D.logSheaf.IsCoherent]
    (G : ParameterGeometry (algebraMap K A) f E M C O D.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F) :
    0 < (Module.finrank K (liftingQuotient π t) : ℤ) ∧
    (Module.finrank K (liftingQuotient π t) : ℤ) ≤ 2 * (euler4 F - 1) := by
  let cmp := U.comparison b a
  letI : Nontrivial (liftingQuotient π t) := P.defect
  letI : FiniteDimensional K (liftingQuotient π t) := cmp.lifting.1
  obtain ⟨hl,ht⟩ := kernel_resolution b a r D G
  have he := wahl_formula M ht (cmp.toGlobal b a G.rational)
  change (Module.finrank K (liftingQuotient π t) : ℤ) =
    (hDim (algebraMap K A) f 1 D.logSheaf : ℤ) + M.matrixFramingSum + 2 * (euler4 F - 1) at he
  have hp : 0 < Module.finrank K (liftingQuotient π t) := Module.finrank_pos
  omega

theorem sheaf_fibre_euler (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation C M T)
    [D.logSheaf.IsCoherent]
    (G : ParameterGeometry (algebraMap K A) f E M C O D.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F) : 1 < euler4 F := by
  obtain ⟨hp,hu⟩ := sheaf_defect_bound b a r D G P U
  omega

theorem no_qhd_sheaf (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation C M T)
    [D.logSheaf.IsCoherent]
    (G : ParameterGeometry (algebraMap K A) f E M C O D.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F)
    (disk : IsDisk F) : False :=
  (ne_of_gt (sheaf_fibre_euler b a r D G P U)) disk.euler

/-- For a connected fibre with vanishing H₄ the same calculation
forces a positive second Betti number. -/
theorem sheaf_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation C M T)
    [D.logSheaf.IsCoherent]
    (G : ParameterGeometry (algebraMap K A) f E M C O D.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F)
    [PathConnectedSpace F] (h : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  have he := sheaf_fibre_euler b a r D G P U
  unfold euler4 alt at he
  rw [betti_zero,betti_vanish h] at he
  omega

/-- Version using the two local normal-crossing Jacobian tests.
Both affine surjectivity assertions are derived. -/
theorem no_qhd_snc (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) {V : OpenCech.Cover X}
    [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)] (D : OpenCech.NormalEquations C M T V)
    [D.presentation.logSheaf.IsCoherent]
    (G : ParameterGeometry (algebraMap K A) f E M C O D.presentation.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F)
    (disk : IsDisk F) : False :=
  no_qhd_sheaf b a r D.presentation G P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.FibreData.defect
#print axioms QHD.StacksBridge.sheaf_defect_bound
#print axioms QHD.StacksBridge.sheaf_fibre_euler
#print axioms QHD.StacksBridge.no_qhd_sheaf
#print axioms QHD.StacksBridge.sheaf_betti_two
#print axioms QHD.StacksBridge.no_qhd_snc
