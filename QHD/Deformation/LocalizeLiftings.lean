import QHD.Deformation.VerticalSpecialization
import StacksFrontier.RingTheory.Derivation.Localization

/-! # Localization of the obstruction to lifting a derivation

No domain hypothesis is used. Descending a lift takes three denominators.
One clears the functional, one kills its value on the parameter and one
turns the comparison on the localized fibre into equality on the chart.
-/

noncomputable section

universe u

namespace QHD.Deformation.Localize

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

variable {K C A : Type u} [Field K] [CommRing C] [CommRing A]
    [Algebra K C] [Algebra K A] [Algebra C A] [IsScalarTower K C A]
    (S : Submonoid C) [IsLocalization S A]

def extend (K A : Type u) [Field K] [CommRing A] [Algebra K C] [Algebra K A]
    [Algebra C A] [IsScalarTower K C A] (S : Submonoid C) [IsLocalization S A] :
    Derivation K C C →ₗ[K] Derivation K A A where
  toFun d := d.localization S A
  map_add' d e := by
    apply Derivation.ext_of_isLocalization S A
    intro x
    change (d+e).localization S A (algebraMap C A x) =
      d.localization S A (algebraMap C A x) + e.localization S A (algebraMap C A x)
    simp only [Derivation.localization_algebraMap,Derivation.add_apply,map_add]
  map_smul' k d := by
    apply Derivation.ext_of_isLocalization S A
    intro x
    change (k • d).localization S A (algebraMap C A x) = k • d.localization S A (algebraMap C A x)
    rw [Derivation.localization_algebraMap,Derivation.localization_algebraMap]
    change algebraMap C A (k • d x) = k • algebraMap C A (d x)
    exact (IsScalarTower.toAlgHom K C A).toLinearMap.map_smul k (d x)

theorem extend_smul (c : C) (d : Derivation K C C) :
    extend K A S (c • d) = algebraMap C A c • extend K A S d := by
  apply Derivation.ext_of_isLocalization S A
  intro x
  change (c • d).localization S A (algebraMap C A x) =
    algebraMap C A c * d.localization S A (algebraMap C A x)
  rw [Derivation.localization_algebraMap,Derivation.localization_algebraMap]
  exact map_mul (algebraMap C A) c (d x)

theorem clear_derivation [Module.FinitePresentation C (KaehlerDifferential K C)]
    (d : Derivation K A A) :
    ∃ (e : Derivation K C C) (s : S), extend K A S e = algebraMap C A s.val • d := by
  let j := Algebra.linearMap C A
  letI : IsLocalizedModule S j :=
    (isLocalizedModule_iff_isBaseChange S A j).mpr (IsBaseChange.linearMap C A)
  obtain ⟨g,s,hg⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    S j (d.compAlgebraMap C).liftKaehlerDifferential
  refine ⟨g.compDer (KaehlerDifferential.D K C),s,?_⟩
  apply Derivation.ext_of_isLocalization S A
  intro x
  change (g.compDer (KaehlerDifferential.D K C)).localization S A (algebraMap C A x) =
    algebraMap C A s.val * d (algebraMap C A x)
  rw [Derivation.localization_algebraMap]
  have h : j (g (KaehlerDifferential.D K C x)) =
      s.val • (d.compAlgebraMap C).liftKaehlerDifferential (KaehlerDifferential.D K C x) :=
    LinearMap.congr_fun hg _
  rw [Derivation.liftKaehlerDifferential_comp_D,Algebra.smul_def] at h
  exact h

theorem clear_eq [Module.Finite C (KaehlerDifferential K C)]
    (d e : Derivation K C C) (h : extend K A S d = extend K A S e) :
    ∃ s : S, s.val • d = s.val • e := by
  let j := Algebra.linearMap C A
  letI : IsLocalizedModule S j :=
    (isLocalizedModule_iff_isBaseChange S A j).mpr (IsBaseChange.linearMap C A)
  have he : j.comp d.liftKaehlerDifferential = j.comp e.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    apply Derivation.ext
    intro x
    have eq : d.localization S A (algebraMap C A x) = e.localization S A (algebraMap C A x) :=
      congrArg (fun v : Derivation K A A => v (algebraMap C A x)) h
    change j (d.liftKaehlerDifferential (KaehlerDifferential.D K C x)) =
      j (e.liftKaehlerDifferential (KaehlerDifferential.D K C x))
    rw [Derivation.localization_algebraMap,Derivation.localization_algebraMap] at eq
    rw [Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D]
    exact eq
  obtain ⟨s,hs⟩ := Module.Finite.exists_smul_of_comp_eq_of_isLocalizedModule S j _ _ he
  refine ⟨s,?_⟩
  apply Derivation.ext
  intro x
  have hh : s.val • d.liftKaehlerDifferential (KaehlerDifferential.D K C x) =
      s.val • e.liftKaehlerDifferential (KaehlerDifferential.D K C x) :=
    LinearMap.congr_fun hs _
  rw [Derivation.liftKaehlerDifferential_comp_D,Derivation.liftKaehlerDifferential_comp_D] at hh
  exact hh

variable {T B : Type u} [CommRing T] [CommRing B]
    [Algebra K T] [Algebra K B] [Algebra T B] [IsScalarTower K T B]
    (U : Submonoid T) [IsLocalization U B]
    {q : T →ₐ[K] C} {π : B →ₐ[K] A} {t : T}
    (P : SpecialFibre q t) (L : SpecialFibre π (algebraMap T B t))
    (sq : ∀ b, π (algebraMap T B b) = algebraMap C A (q b))

include P L sq in
theorem commute (D : verticalDerivations K t)
    (E : verticalDerivations K (algebraMap T B t)) (h : E.val = extend K B U D.val) :
    extend K A S (P.reduceVerticalDerivation D) = L.reduceVerticalDerivation E := by
  apply Derivation.ext_of_isLocalization S A
  intro x
  obtain ⟨b,rfl⟩ := P.onto x
  change (P.reduceVerticalDerivation D).localization S A (algebraMap C A (q b)) = _
  rw [Derivation.localization_algebraMap,P.reduceVerticalDerivation_apply,
    ← sq,← sq,L.reduceVerticalDerivation_apply,h]
  change π (algebraMap T B (D.val b)) = π (D.val.localization U B (algebraMap T B b))
  rw [Derivation.localization_algebraMap]

include P L sq U in
theorem lift_forward {d : Derivation K C C} (hd : d ∈ verticalSubmodule P.onto t) :
    extend K A S d ∈ verticalSubmodule L.onto (algebraMap T B t) := by
  let v : verticalSubmodule P.onto t := ⟨d,hd⟩
  obtain ⟨D,hD⟩ := P.verticalReduction_surjective v
  have e : P.reduceVerticalDerivation D = d := congrArg Subtype.val hD
  let E : verticalDerivations K (algebraMap T B t) :=
    ⟨D.val.localization U B,by
      change D.val.localization U B (algebraMap T B t) = 0
      rw [Derivation.localization_algebraMap,show D.val t = 0 from D.property,map_zero]⟩
  rw [← e,commute S U P L sq D E rfl]
  exact (L.verticalReduction E).property

include U in
theorem clear_vertical [Module.FinitePresentation T (KaehlerDifferential K T)]
    (D : verticalDerivations K (algebraMap T B t)) :
    ∃ (E : verticalDerivations K t) (s : U),
      extend K B U E.val = algebraMap T B s.val • D.val := by
  obtain ⟨e,s,he⟩ := clear_derivation U D.val
  have hz : algebraMap T B (e t) = 0 := by
    rw [← Derivation.localization_algebraMap e U B]
    change extend K B U e (algebraMap T B t) = 0
    rw [he]
    change algebraMap T B s.val * D.val (algebraMap T B t) = 0
    rw [show D.val (algebraMap T B t) = 0 from D.property,mul_zero]
  obtain ⟨b,hb⟩ := (IsLocalization.map_eq_zero_iff U B _).mp hz
  refine ⟨⟨b.val • e,hb⟩,b*s,?_⟩
  change extend K B U (b.val • e) = algebraMap T B (b.val * s.val) • D.val
  rw [extend_smul,he,smul_smul,map_mul]

include P L sq in
theorem lift_backward [Module.FinitePresentation T (KaehlerDifferential K T)]
    [Module.Finite C (KaehlerDifferential K C)] (maps : ∀ u : U, q u.val ∈ S)
    (d : Derivation K C C)
    (hd : extend K A S d ∈ verticalSubmodule L.onto (algebraMap T B t)) :
    ∃ s : S, s.val • d ∈ verticalSubmodule P.onto t := by
  let v : verticalSubmodule L.onto (algebraMap T B t) := ⟨_,hd⟩
  obtain ⟨D,hD⟩ := L.verticalReduction_surjective v
  obtain ⟨E,s,he⟩ := clear_vertical U D
  let F : verticalDerivations K (algebraMap T B t) := algebraMap T B s.val • D
  have eq := commute S U P L sq E F he.symm
  have hr : L.reduceVerticalDerivation F =
      algebraMap C A (q s.val) • extend K A S d := by
    have a := L.verticalReduction.map_smulₛₗ (algebraMap T B s.val) D
    rw [hD] at a
    rw [← sq]
    exact congrArg Subtype.val a
  rw [hr,← extend_smul] at eq
  obtain ⟨a,ha⟩ := clear_eq S _ _ eq
  refine ⟨a * (⟨q s.val,maps s⟩ : S),?_⟩
  change (a.val * q s.val) • d ∈ verticalSubmodule P.onto t
  rw [mul_smul,← ha]
  exact (verticalSubmodule P.onto t).smul_mem _ (P.verticalReduction E).property

end QHD.Deformation.Localize
