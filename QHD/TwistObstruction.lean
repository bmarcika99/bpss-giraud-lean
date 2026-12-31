import QHD.ComponentGeometry
import QHD.StacksBridge.NormalQuasicoherence
import QHD.SheafObstruction

/-! # The obstruction with one-component restriction data

This entry point keeps the flat-fibre, compactification, and
normal-equation assumptions visible. It does not assume identifications
for arbitrary effective cycles, tangent lifts for arbitrary sections,
separation off the edges, or quasi-coherence of the normal sum. -/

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

attribute [local instance] normalSum_qc

variable [IsLocalRing A] [IsNoetherianRing A] [IsProper f]
    [O.IsCoherent] [L.IsCoherent] [T.IsQuasicoherent]
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {J : Type w} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J} {F : TopCat.{0}}

theorem component_defect_bound (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalPresentation C M T)
    [D.logSheaf.IsCoherent]
    (G : ComponentGeometry (algebraMap K A) f E M C O D.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F) :
    0 < (Module.finrank K (liftingQuotient π t) : ℤ) ∧
    (Module.finrank K (liftingQuotient π t) : ℤ) ≤ 2 * (euler4 F - 1) :=
  sheaf_defect_bound b a r D G.parameters P U

theorem no_qhd_components (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) {V : OpenCech.Cover X}
    [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)] (D : OpenCech.NormalEquations C M T V)
    [D.presentation.logSheaf.IsCoherent]
    (G : ComponentGeometry (algebraMap K A) f E M C O D.presentation.logSheaf L H)
    (P : FibreData π t R) (U : CompactSurfaces π t ι f O T Z₀ Z W F)
    (disk : IsDisk F) : False :=
  no_qhd_snc b a r D G.parameters P U disk

end QHD.StacksBridge

#print axioms QHD.StacksBridge.component_defect_bound
#print axioms QHD.StacksBridge.no_qhd_components
