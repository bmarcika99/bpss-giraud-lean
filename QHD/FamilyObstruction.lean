import QHD.PicardObstruction
import QHD.StacksBridge.FamilyComparison
import StacksFrontier.AlgebraicGeometry.CoherenceCriteria.Basic

/-! # Two-node obstruction with a proper flat family

The comparison uses actual singular pairs, the projection onto the
defect module, and a single proper family. The hypotheses on the
resolution and the remaining compactification data are explicit.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice
open QHD.Deformation.RationalHomology
open Stacks.AlgebraicGeometry.CoherenceCriteria

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] [Algebra ℚ K] [CharZero K]
    {X : Scheme.{u}} {E : ι → X.IdealSheafData} {L T : X.Modules}
    {f : X ⟶ Spec (.of A)} {H : Type w} [Field H] [Algebra K H]
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {V : OpenCech.Cover X} [Algebra K Γ(X,V.U)] [Algebra K Γ(X,V.V)]
    [Algebra K A] [IsNoetherianRing A] [IsProper f] [T.IsCoherent]
    {C : ι → EmbeddedLine (algebraMap K A) f}

/-- The three auxiliary coherence instances on the resolution are
consequences of properness, invertibility and the normal presentation. -/
abbrev ResolutionInput (D : OpenCech.NormalEquations C M T V)
    (E : ι → X.IdealSheafData) (L : X.Modules) (inv : InvertibleLine L)
    (H : Type w) [Field H] [Algebra K H] :=
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : L.IsCoherent := @isCoherent_of_isInvertible X _ L inv
  letI : D.presentation.logSheaf.IsCoherent := D.log_coherent
  PicardGeometry D E L H

variable {B R : Type u} [CommRing B] [CommRing R] [IsDomain R]
    [Algebra K B] [Algebra R B] [Module.Flat R B]
    [IsNoetherianRing B] [Algebra.EssFiniteType K B]
    {π : B →ₐ[K] A} {t : B} [IsLocalRing A]
    {J : Type u} [Field J] {Z₀ Z : SurfaceData K} {W : SurfaceData J}
    {F : TopCat.{0}} [Z₀.tangent.IsCoherent]

theorem family_betti_two (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    {inv : InvertibleLine L} (G : ResolutionInput D E L inv H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    [PathConnectedSpace F] (hf : FiniteHomology F) (ht : IsZero (RationalHomology.H F 4)) :
    1 + betti F 1 + betti F 3 ≤ betti F 2 := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : T.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent T
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : L.IsCoherent := @isCoherent_of_isInvertible X _ L inv
  letI : D.presentation.logSheaf.IsCoherent := D.log_coherent
  let G' : PicardGeometry D E L H := G
  exact sheaf_betti_two b a r D.presentation G'.components.parameters P (U.compact hf ht) ht

theorem no_qhd_family (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (r : ExceptionalFamily f E) (D : OpenCech.NormalEquations C M T V)
    {inv : InvertibleLine L} (G : ResolutionInput D E L inv H)
    (P : FibreData π t R) (U : FamilyComparison P.onto t ι f (structureModule X) T Z₀ Z W F)
    (disk : IsDisk F) : False := by
  letI := disk.1
  have e := family_betti_two b a r D (inv := inv) G P U disk.finite (disk.2 4 (by decide))
  rw [betti_vanish (disk.2 1 (by decide)),betti_vanish (disk.2 3 (by decide)),
    betti_vanish (disk.2 2 (by decide))] at e
  omega

end QHD.StacksBridge

#print axioms QHD.StacksBridge.family_betti_two
#print axioms QHD.StacksBridge.no_qhd_family
