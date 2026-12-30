import QHD.StacksBridge.GoodCharacteristicPowerAtlas
import QHD.StacksBridge.GoodCharacteristicGeometry
import QHD.GoodCharacteristic.GraphCertificate
import QHD.GoodCharacteristic.EnoughScalars

/-! # The intrinsic BPSS bound in good characteristic

This is the same intrinsic logarithmic inequality as
`abc_logarithmic_bound`, with characteristic zero replaced by the
graph-only condition `M.GoodCharacteristic K`.

The arithmetic condition provides both the invertible residue and
determinant factors and the finite supply of scalars needed to construct
the charts. The proof constructs its power atlas and parameter geometry
from the full exceptional divisor; neither infinitude of the field nor
additional geometric comparison data is assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry.CoherenceCriteria

universe u v

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Lattice OpenCech LogTangent
open QHD.GoodCharacteristic

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 560000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A]
    [Algebra K A] [Algebra.EssFiniteType K A] [IsLocalRing A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}

section Construction

variable [IsNoetherianRing A] [NeZero (2 : K)]

/-- Construct the line-frame geometry, retaining the chosen power
exponent, from the full exceptional divisor. `LineFrameGeometry.parameters`
then constructs all component and forest data from these frames. -/
theorem exists_line_frame_geometry_of_full_exceptional_divisor_goodCharacteristic
    (hK : EnoughScalars K M.chartCardinalityBound)
    (b : Built k g m) (R : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f)
    (iso : IsIso (f ∣_ puncturedSpectrum A))
    (C : ι → EmbeddedLine (algebraMap K A) f)
    (H : FullExceptionalDivisor C M)
    (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X)))
    (extra : ℕ) (hp : (M.logPower extra : K) ≠ 0) :
    ∃ (C' : ι → EmbeddedLine (algebraMap K A) f) (V : Cover X)
      (D : TangentCharts C' (lineIdeals C) M V),
      letI : IsProper f := isProper_of_isProjectiveMorphism f proj
      letI : IsIntegral X :=
        resolution_integral_cartier b R (H.family proj iso) D.divisors
      letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
      letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
      letI : Algebra K X.functionField :=
        CodimOne.fieldAlgebra (algebraMap K A) f
      letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
        (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
          D.cotangent_rank_two (H.family proj iso)
      ∃ G : LineFrameGeometry D X.functionField, G.power.extra = extra := by
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  let r : ExceptionalFamily f (lineIdeals C) := H.family proj iso
  obtain ⟨C',V,D,hAtlas⟩ :=
    exists_power_atlas_of_full_exceptional_divisor_of_enoughScalars
      hK b R proj iso C H nodes rational extra hp
  letI : IsIntegral X := resolution_integral_cartier b R r D.divisors
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : Algebra K X.functionField := CodimOne.fieldAlgebra (algebraMap K A) f
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    D.cotangent_rank_two r
  obtain ⟨d,B,_divisor,centered,he⟩ := hAtlas
  let snc : D.transverse :=
    Crossings.transverse D (Classical.choose nodes) (abc_diagonal_bounds b R).1
      (b.realized_tree R).isAcyclic R.simple
  obtain ⟨scalar⟩ :=
    CodimOne.scalarCover snc (D.normal r) (Classical.choose nodes) centered
  let G : LineFrameGeometry D X.functionField := {
    nodes := nodes
    rational := rational
    snc := snc
    power := d
    charts := B
    cover := scalar }
  exact ⟨C',V,D,G,he⟩

end Construction

variable {C : ι → EmbeddedLine (algebraMap K A) f}

/-- The BPSS bound together with finiteness and the tangent dimension
formula, under the same graph-dependent good-characteristic condition. -/
theorem abc_logarithmic_cohomology_goodCharacteristic
    (good : M.GoodCharacteristic K)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    let S := logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)
    let T := tangentSheaf (resolutionOver (algebraMap K A) f)
    FiniteDimensional K (fieldH (algebraMap K A) f 1 S) ∧
    FiniteDimensional K (fieldH (algebraMap K A) f 1 T) ∧
      (hDim (algebraMap K A) f 1 S : ℤ) + M.matrixFramingSum ≤ 0 ∧
      (hDim (algebraMap K A) f 1 T : ℤ) =
        hDim (algebraMap K A) f 1 S + ∑ i, (-M.entry i i - 1) := by
  letI : IsNoetherianRing A := Algebra.EssFiniteType.isNoetherianRing K A
  letI : IsProper f := isProper_of_isProjectiveMorphism f proj
  have hc := M.cutConnected_of_connected (b.realized_connected a)
  obtain ⟨cert,hfactorial,hbad⟩ := M.certificate_of_goodCharacteristic
    hc (abc_diagonal_bounds b a).1 nodes good
  letI : NeZero (2 : K) :=
    ⟨(M.geometricBadInteger_factors 0 cert.W cert.T cert.q hbad).1⟩
  have hK : EnoughScalars K M.chartCardinalityBound :=
    enoughScalars_of_factorial hfactorial
  obtain ⟨C',V,D,hG⟩ :=
    exists_line_frame_geometry_of_full_exceptional_divisor_goodCharacteristic
      hK b a proj iso C H nodes rational 0
      (M.logPower_ne_zero_of_geometricBadInteger 0 cert.W cert.T cert.q hbad)
  let r : ExceptionalFamily f (lineIdeals C) := H.family proj iso
  letI : IsIntegral X := resolution_integral_cartier b a r D.divisors
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  letI : (structureModule X).IsCoherent := structureSheaf_isCoherent X
  letI : Algebra K X.functionField := CodimOne.fieldAlgebra (algebraMap K A) f
  letI : SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2 :=
    D.cotangent_rank_two r
  obtain ⟨G,he⟩ := hG
  apply G.goodCharacteristic_intrinsic_cohomology r b a cert.least cert.effective
    cert.correction cert.chain cert.left_node cert.right_node
  rw [he]
  exact hbad

/-- The BPSS inequality with the original geometric hypotheses and
characteristic zero replaced by a single graph-dependent arithmetic
condition. This theorem also applies when K is finite. -/
theorem abc_logarithmic_bound_goodCharacteristic
    (good : M.GoodCharacteristic K)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    (hDim (algebraMap K A) f 1
      (logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)) : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  (abc_logarithmic_cohomology_goodCharacteristic good b a proj iso H nodes rational).2.2.1

/-- The new construction recovers the characteristic-zero conclusion
with the same inputs. -/
theorem abc_logarithmic_bound_of_charZero_via_goodCharacteristic [CharZero K]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (proj : IsProjectiveMorphism f) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M)
    (rational : Subsingleton (fieldH (algebraMap K A) f 1 (structureModule X))) :
    (hDim (algebraMap K A) f 1
      (logarithmicTangentSheaf (resolutionOver (algebraMap K A) f) (lineIdeals C)) : ℤ) +
      M.matrixFramingSum ≤ 0 :=
  abc_logarithmic_bound_goodCharacteristic (M.goodCharacteristic_of_charZero K)
    b a proj iso H nodes rational

end QHD.StacksBridge
