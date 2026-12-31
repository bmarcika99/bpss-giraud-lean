import QHD.StacksBridge.SurfaceRRCurve
import StacksFrontier.AlgebraicGeometry.Divisors.Meromorphic.RegularSectionExistenceReduced
import StacksFrontier.AlgebraicGeometry.Meromorphic.DenominatorQuasicoherent

/-! # Riemann–Roch for a line twist of a rank-two bundle on a surface

Choose a regular meromorphic section of the line bundle. Its denominator
ideal embeds both in O and in the line bundle, with both quotients supported
in dimension at most one (Stacks 02OZ and 02P0). Thus the Euler difference
has equal values on O and the line bundle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

universe u

namespace QHD.StacksBridge.SurfaceRR

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 350000

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (.of K)) [IsProper p]
  (E : X.Modules) [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u} E 2]

/-- Passing across a monomorphism which is an isomorphism off a closed
nowhere dense subset does not change the Euler difference on a surface. -/
theorem defect_of_mono (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    {A B : X.Modules} (φ : A ⟶ B) (hm : Mono φ)
    (hA : A.IsCoherent) (hB : B.IsCoherent)
    {T : Set X} (ht : IsClosed T) (hn : IsNowhereDense T)
    (hs : _root_.SheafOfModules.supp (cokernel φ) ⊆ T) :
    defect p E B = defect p E A := by
  letI : IsNoetherian X :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isNoetherian_of_isProper_over_field K p
  have hc : (cokernel φ).IsCoherent := _root_.SheafOfModules.cokernel_isCoherent φ
  have hdim : topologicalKrullDim T ≤ 1 := by
    simpa only [Nat.cast_one] using hn.topologicalKrullDim_le_of_le_natCast_succ ht 1 hd
  rw [defect_cokernel p E φ hm hA hB hc,
    defect_of_dim_support_le_one p E _ hc ((topologicalKrullDim_le_of_subset hs).trans hdim),
    add_zero]

/-- The correction to the rank and determinant terms is independent of
the line bundle. The two inclusions have literally the same source. -/
theorem defect_line [AlgebraicGeometry.IsReduced X]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    defect p E L = defect p E (unit X) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI h : AlgebraicGeometry.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L :=
    (Stacks.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ L).mp hL
  have hLc : L.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ L hL
  obtain ⟨s, hs⟩ := exists_isRegularMeromorphicSection_of_isReduced X
    (finite_irreducibleComponents_of_isCompact X) L
  have hi : Mono (denominatorIdealι X L s) := by
    have := mono_toMeromorphicSectionSheafAsModule X L h
    exact pullback.fst_of_mono
  have hm := denominatorIdeal_section_mono X L s h hs
  have hI : (denominatorIdeal X L s).IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherentSubquotients.isCoherent_of_mono X _ (unit X)
      (denominatorIdeal X L s) (unit_coherent p)
      (denominatorIdeal_isQuasicoherent X L s h) (denominatorIdealι X L s) hi
  obtain ⟨T, ht, hn, hsub⟩ := denominatorIdeal_inclusion_support X L s h
  obtain ⟨U, hu, hu', hsub'⟩ := denominatorIdeal_section_support X L s h hs
  exact (defect_of_mono p E hd (denominatorIdealMul X L s) hm hI hLc hu hu' hsub').trans
    (defect_of_mono p E hd (denominatorIdealι X L s) hi hI (unit_coherent p) ht hn hsub).symm

/-- The intersection number of line bundles in the Euler pairing. -/
def intersection (p : X ⟶ Spec (.of K)) (L M : X.Modules) : ℤ :=
  chi p (tensor L M) - chi p L - chi p M + chi p (unit X)

/-- The change of the Euler characteristic of E under tensoring by L
is the sum of the changes for O and det E. -/
theorem twist_difference [AlgebraicGeometry.IsReduced X]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    chi p (tensor E L) - chi p E =
      (chi p L - chi p (unit X)) + (chi p (tensor (det E) L) - chi p (det E)) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  letI := det_rank E
  have hc : L.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ L hL
  have e := defect_line p E hd L hL
  rw [defect_unit p E] at e
  unfold defect at e
  rw [chi_comm p (coherent p E 2) hc, chi_comm p (coherent p (det E) 1) hc]
  omega

theorem twist_rr [AlgebraicGeometry.IsReduced X]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (L : X.Modules) (hL : Stacks.SheafOfModules.IsInvertible X.presheaf X.ringCatIsSheaf L) :
    chi p (tensor E L) =
      chi p E + 2 * (chi p L - chi p (unit X)) + intersection p (det E) L := by
  have d := twist_difference p E hd L hL
  unfold intersection
  omega

end QHD.StacksBridge.SurfaceRR
