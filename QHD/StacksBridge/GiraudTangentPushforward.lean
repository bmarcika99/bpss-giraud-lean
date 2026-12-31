import QHD.StacksBridge.GiraudTangentStalk

/-! # The tangent pushforward of the compact BPSS resolution

Extension from the punctured target uses the ordinary tangent sheaf
on both sides. The source depth is obtained from the logarithmic
lifting calculation on the actual local resolution.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Stacks.FormalFunctions Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge

open QHD.Numerical QHD.Geometry QHD.Deformation QHD.Lattice OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 600000

variable {Y Z : Scheme.{u}}

/-- At depth two the two adjunction units identify the modules with
the pushforwards of their restrictions. -/
def TangentLift.extend [IsLocallyNoetherian Y] (U : Y.Opens)
    {F G : Y.Modules} [F.IsCoherent] [G.IsCoherent]
    (hF : ∀ y : Y, y ∉ (U : Set Y) →
      (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (F.presheaf.stalk y))
    (hG : ∀ y : Y, y ∉ (U : Set Y) →
      (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (G.presheaf.stalk y))
    (e : (Scheme.Modules.restrictFunctor U.ι).obj F ≅
      (Scheme.Modules.restrictFunctor U.ι).obj G) : F ≅ G := by
  let L := Scheme.Modules.pullbackPushforwardAdjunction U.ι
  letI : IsIso (L.unit.app F) :=
    AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two Y F U hF
  letI : IsIso (L.unit.app G) :=
    AlgebraicGeometry.isIso_unit_restrict_pushforward_of_depth_ge_two Y G U hG
  let i := Scheme.Modules.restrictFunctorIsoPullback U.ι
  exact asIso (L.unit.app F) ≪≫
    (Scheme.Modules.pushforward U.ι).mapIso ((i.app F).symm ≪≫ e ≪≫ i.app G) ≪≫
    (asIso (L.unit.app G)).symm

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {k : Kind} {g : QHD.Lattice.Graph} {m : ℕ}
    {K : Type u} [Field K] [CharZero K] [IsIntegral Y] [IsNormal Y]
    (p : Y ⟶ Spec (.of K)) (ρ : Z ⟶ Y)
    [LocallyOfFinitePresentation p] [LocallyOfFinitePresentation (ρ ≫ p)]
    (x : Y) [algK : Algebra K (Y.presheaf.stalk x)]
    [essK : Algebra.EssFiniteType K (Y.presheaf.stalk x)]
    {C : ι → EmbeddedLine (algebraMap K (Y.presheaf.stalk x)) (stalkBaseChangeStructure ρ x)}

/-- The tangent identification required in Wahl's Leray calculation.
Projectivity is only required over the marked local spectrum. -/
def Leray.giraud_tangent_pushforward [IsProper ρ]
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hx : IsClosed ({x} : Set Y))
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩ : Y.Opens)))
    (proj : IsProjectiveMorphism (stalkBaseChangeStructure ρ x))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k)) :
    (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p)) ≅ tangentSheaf p := by
  -- Preserve the caller's exact coefficient structures at the marked stalk.
  letI : Algebra K (Y.presheaf.stalk x) := algK
  letI : Algebra.EssFiniteType K (Y.presheaf.stalk x) := essK
  letI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian p
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ p)
  letI : IsNoetherianRing (Y.presheaf.stalk x) := Algebra.EssFiniteType.isNoetherianRing K _
  letI : IsIntegrallyClosed (Y.presheaf.stalk x) := IsNormal.stalk_normal x
  let U : Y.Opens := ⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩
  let F := (Scheme.Modules.pushforward ρ).obj (tangentSheaf (ρ ≫ p))
  letI : F.IsCoherent := Leray.resolution_tangent_pushforward_isCoherent p ρ
  letI : (tangentSheaf p).IsCoherent := relativeTangent_coherent p
  have iso := Leray.stalkBaseChangeStructure_isIso_punctured_of_isIso_away ρ x hx away
  have sing : 3 ≤ (IsLocalRing.maximalIdeal (Y.presheaf.stalk x)).spanFinrank :=
    embedding_dimension_of_projective_resolution (K := K) (A := Y.presheaf.stalk x)
      (X := stalkBaseChange ρ x) (f := stalkBaseChangeStructure ρ x)
      b a proj iso H rat
  have dim : (2 : WithBot ℕ∞) ≤ ringKrullDim (Y.presheaf.stalk x) :=
    TangentLift.local_dimension (A := Y.presheaf.stalk x) sing
  have at_x (y : Y) (hy : y ∉ (U : Set Y)) : y = x := by
    change ¬ y ≠ x at hy
    exact not_not.mp hy
  have source : ∀ y : Y, y ∉ (U : Set Y) →
      (2 : ℕ∞) ≤ Module.depth (Y.presheaf.stalk y)
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk y)) (F.presheaf.stalk y) := by
    intro y hy
    have eq := at_x y hy
    subst y
    obtain ⟨e⟩ := TangentLift.tangent_stalk
      (p := p) (ρ := ρ) (x := x) (algK := algK) (essK := essK)
      b a proj iso H nodes rat coeff
    rw [Module.depth_eq_depth_of_linearEquiv (IsLocalRing.maximalIdeal (Y.presheaf.stalk x)) e]
    exact TangentLift.depth_derivations (A := Y.presheaf.stalk x) K
      (AlgebraicGeometry.two_le_depth_stalk_of_two_le_ringKrullDim x dim)
  have target := Leray.tangent_depth_two_of_local_dim p U
    (fun y hy => by rw [at_x y hy]; exact dim)
  exact TangentLift.extend (F := F) (G := tangentSheaf p) U source target
    (Leray.resolutionTangentRestrictionIso p ρ U away)

/-- Both Leray edges for a projective compactification. -/
theorem Leray.giraud_edges [IsIntegral Z]
    (projective : IsProjectiveMorphism ρ)
    (b : Built k g m) (a : MatrixRealization g k.finalWeight M)
    (hx : IsClosed ({x} : Set Y)) (bir : IsBirational ρ)
    (away : IsIso (ρ ∣_ (⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩ : Y.Opens)))
    (H : FullExceptionalDivisor C M) (nodes : TwoNodes M) (rat : M.RationalNumerical)
    (coeff : ∀ k, algebraMap K (Y.presheaf.stalk x) k =
      Y.presheaf.germ ⊤ x trivial (baseRingHom K p k)) :
    let f := stalkBaseChangeStructure ρ x
    let a₀ := algebraMap K (Y.presheaf.stalk x)
    Nonempty (LerayEdge p (ρ ≫ p) (structureModule Y) (structureModule Z)
      (fieldH a₀ f 1 (structureModule (stalkBaseChange ρ x)))) ∧
    Nonempty (LerayEdge p (ρ ≫ p) (tangentSheaf p) (tangentSheaf (ρ ≫ p))
      (fieldH a₀ f 1 (tangentSheaf (resolutionOver a₀ f)))) := by
  letI : IsProper ρ := isProper_of_isProjectiveMorphism _ projective
  letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (ρ ≫ p)
  letI : IsNoetherianRing (Y.presheaf.stalk x) := Algebra.EssFiniteType.isNoetherianRing K _
  have proj := Leray.stalkBaseChangeStructure_projective ρ x projective
  have iso := Leray.stalkBaseChangeStructure_isIso_punctured_of_isIso_away ρ x hx away
  have family := H.family proj iso
  have off := Leray.dimension_away_of_restriction ρ x
    (⟨({x} : Set Y)ᶜ,hx.isOpen_compl⟩ : Y.Opens) (fun _ hn => hn) away
  let lift := Leray.giraud_tangent_pushforward p ρ x b a hx away proj H nodes rat coeff
  exact ⟨Leray.functions_edge ρ x p hx family.proj family.closed off coeff bir,
    Leray.tangent_edge ρ x p hx family.proj family.closed off coeff lift⟩

end QHD.StacksBridge
