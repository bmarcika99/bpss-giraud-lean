import QHD.StacksBridge.LineCoverPreparation
import QHD.StacksBridge.LineShift
import QHD.StacksBridge.DualGenerators
import QHD.StacksBridge.DivisorialGerms
import QHD.StacksBridge.AffineExactness
import QHD.StacksBridge.PowerClasses

/-! # The actual scheme-theoretic intersection, without standard traces

For distinct Cartier components I,J, the natural sequence is
  J/IJ --> O/I --> O/(I+J).
Exactness on the right is affine algebra. Injectivity is checked on
small trivializing affines for ONE component, not on a simultaneous
standard cover. No SNC or intersection-scalar hypothesis enters.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Stacks.Algebraization Stacks.Cohomology.FormalFunctions
open AlgebraicGeometry.ProjectiveSpectrum.Proj Stacks.ProjectiveCohomology
open scoped ModuleCat.Algebra

universe u v
namespace QHD.StacksBridge
open QHD.Numerical OpenCech

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000
attribute [local instance] MvPolynomial.gradedAlgebra

namespace IntrinsicIntersection

variable {X : Scheme.{u}}
abbrev source (I J : X.IdealSheafData) := cycleQuotient I (cycleTwist J (structureModule X))
abbrev middle (I : X.IdealSheafData) := cycleQuotient I (structureModule X)
abbrev target (I J : X.IdealSheafData) := middle (I ⊔ J)

abbrev quotientπ (I : X.IdealSheafData) (F : X.Modules) : F ⟶ cycleQuotient I F :=
  cokernel.π (C := X.Modules) (cycleTwistι I F)

variable [hcoh : (structureModule X).IsCoherent]

theorem quotient_onto (I : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent]
    (U : X.affineOpens) : Function.Surjective ((quotientπ I F).app U.val) := by
  letI : (cycleTwist I F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple I 1 F
  exact lift_affine (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules)
    (cycleTwistι I F)) U.property

theorem ideal_value (I : X.IdealSheafData) (U : X.affineOpens) (t : Γ(X,U.val)) :
    (∃ x : Γ(cycleTwist I (structureModule X),U.val),
      (cycleTwistι I (structureModule X)).app U.val x = t) ↔ t ∈ I.ideal U := by
  rw [← idealModule_obj_affine]
  constructor
  · rintro ⟨x,rfl⟩
    exact x.property
  · intro ht
    exact ⟨⟨t,ht⟩,rfl⟩

theorem quotient_zero (I : X.IdealSheafData) (U : X.affineOpens) (t : Γ(X,U.val)) :
    (quotientπ I (structureModule X)).app U.val t = 0 ↔ t ∈ I.ideal U :=
  (exact_app (ShortComplex.shortExact_mk_cokernel_π (C := X.Modules)
    (cycleTwistι I (structureModule X))) U.val t).trans (ideal_value I U t)

include hcoh in
/-- The arrow is induced by the actual ideal inclusion, not an arbitrary
map of line bundles of the same degree. -/
def left (I J : X.IdealSheafData) : source I J ⟶ middle I := by
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  refine cokernel.desc (cycleTwistι I (cycleTwist J F))
    (cycleTwistι J F ≫ quotientπ I F) ?_
  rw [← Category.assoc]
  change iteratedTwistι I J F ≫ quotientπ I F = 0
  rw [← productTwistIso_hom_ι I J F,Category.assoc]
  have h : cycleTwistι (I * J) F ≫ quotientπ I F = 0 := by
    rw [mul_comm I J,← cycleStepInclusion_comp_ι J I F,Category.assoc]
    change cycleStepInclusion J I F ≫
      (cycleTwistι I F ≫ cokernel.π (cycleTwistι I F)) = 0
    rw [cokernel.condition,comp_zero]
  rw [h,comp_zero]

@[reassoc]
theorem left_π (I J : X.IdealSheafData) :
    quotientπ I (cycleTwist J (structureModule X)) ≫ left I J =
      cycleTwistι J (structureModule X) ≫ quotientπ I (structureModule X) := by
  unfold left
  exact cokernel.π_desc _ _ _

/-- The canonical quotient onto the sum ideal. -/
def right (I J : X.IdealSheafData) : middle I ⟶ target I J :=
  idealPowerQuotientMap I (I ⊔ J) 1 1 (by simpa only [pow_one] using
    (le_sup_left : I ≤ I ⊔ J)) (𝟙 (structureModule X))

@[reassoc]
theorem right_π (I J : X.IdealSheafData) :
    quotientπ I (structureModule X) ≫ right I J =
      quotientπ (I ⊔ J) (structureModule X) := by
  unfold right
  rw [idealPowerQuotientMap_π,Category.id_comp]

private theorem left_apply (I J : X.IdealSheafData) (U : X.affineOpens)
    (x : Γ(cycleTwist J (structureModule X),U.val)) :
    (left I J).app U.val ((quotientπ I (cycleTwist J (structureModule X))).app U.val x) =
      (quotientπ I (structureModule X)).app U.val ((cycleTwistι J (structureModule X)).app U.val x) := by
  rw [← comp_apply,left_π,comp_apply]

private theorem right_apply (I J : X.IdealSheafData) (U : X.affineOpens)
    (x : Γ(X,U.val)) :
    (right I J).app U.val ((quotientπ I (structureModule X)).app U.val x) =
      (quotientπ (I ⊔ J) (structureModule X)).app U.val x := by
  rw [← comp_apply,right_π]

include hcoh in
/-- Right exactness on EVERY affine, with no geometric assumptions on
how the two divisors meet. -/
theorem exact_right (I J : X.IdealSheafData) (U : X.affineOpens) :
    Function.Exact ((left I J).app U.val) ((right I J).app U.val) ∧
      Function.Surjective ((right I J).app U.val) := by
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : (cycleTwist J F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F
  constructor
  · intro x
    obtain ⟨t,rfl⟩ := quotient_onto I F U x
    rw [right_apply,quotient_zero]
    change t ∈ I.ideal U ⊔ J.ideal U ↔ _
    constructor
    · intro ht
      obtain ⟨a,ha,b,hb,e⟩ := Submodule.mem_sup.mp ht
      obtain ⟨z,hz⟩ := (ideal_value J U b).mpr hb
      refine ⟨(quotientπ I (cycleTwist J F)).app U.val z,?_⟩
      rw [left_apply,hz,← e,map_add,(quotient_zero I U a).mpr ha,zero_add]
    · rintro ⟨x,hx⟩
      obtain ⟨z,rfl⟩ := quotient_onto I (cycleTwist J F) U x
      rw [left_apply] at hx
      let b := (cycleTwistι J F).app U.val z
      have hb : b ∈ J.ideal U := (ideal_value J U b).mp ⟨z,rfl⟩
      have ha : t-b ∈ I.ideal U := (quotient_zero I U (t-b)).mp (by
        rw [map_sub,← hx,sub_self])
      exact Submodule.mem_sup.mpr ⟨t-b,ha,b,hb,sub_add_cancel _ _⟩
  · intro x
    obtain ⟨t,rfl⟩ := quotient_onto (I ⊔ J) F U x
    exact ⟨(quotientπ I F).app U.val t,right_apply I J U t⟩

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}

include hcoh in
/-- Identify the source with the actual restricted Cartier line. -/
theorem source_iso (D : CartierConfiguration Y E M) (i j : ι) :
    Nonempty (source (E i) (E j) ≅ (Y i).push (-M.entry i j)) := by
  have h := D.single i j
  simpa only [onComponent,onCycle,twisted,ideal_basis,source] using h

include hcoh in
theorem middle_iso (D : CartierConfiguration Y E M) (i : ι) :
    Nonempty (middle (E i) ≅ (Y i).push 0) := by
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  obtain ⟨a⟩ := (Y i).pullback_iso F (Pluri.unit_inv X)
  rw [Pluri.unit_class,map_zero] at a
  exact ⟨(Y i).quotientIso (E i) (D.ideal i) F ≪≫
    (Scheme.Modules.pushforward (Y i).j).mapIso a⟩

variable [IsLocalRing A]

/-- Distinct fibre components do not contain one another. -/
theorem support_not_subset (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    ¬ ((E i).support : Set X) ⊆ ((E j).support : Set X) := by
  intro h
  have hs : r.fibreSupport i ⊆ r.fibreSupport j := fun _ hx => h hx
  exact r.fibreSupport_distinct D neg ne (Set.Subset.antisymm hs
    ((r.fibreSupport_component D i).2 (r.fibreSupport_component D j).1 hs))

/-- The generic point of E_i lies in no other labelled component. -/
theorem generic_avoids (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) :
    (Y i).j (genericPoint (pLine K)) ∉ (E j).support := by
  classical
  let V : (pLine K).Opens := ⟨(Y i).j ⁻¹' ((E j).support : Set X)ᶜ,
    (E j).support.isClosed.isOpen_compl.preimage (Y i).j.continuous⟩
  have hn : Nonempty V := by
    by_contra h
    apply support_not_subset r D neg ne
    intro x hx
    rw [D.support_range i] at hx
    obtain ⟨p,rfl⟩ := hx
    by_contra hp
    exact h ⟨⟨p,hp⟩⟩
  exact ((genericPoint_spec (pLine K)).mem_open_set_iff V.isOpen).mpr (by simpa using hn)

/-- On any affine meeting E_i, the component ideal is prime and the
other ideal is not contained in it. -/
theorem affine_prime_distinct (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j)
    (U : X.affineOpens) (hn : Nonempty ((Y i).j ⁻¹ᵁ U.val)) :
    ((E i).ideal U).IsPrime ∧ ¬ (E j).ideal U ≤ (E i).ideal U := by
  let L := Y i
  letI : Nonempty (L.j ⁻¹ᵁ U.val) := hn
  let e := (L.j.app U.val).hom
  have he : RingHom.ker e = (E i).ideal U := by
    rw [← D.ideal i,L.j.ker_apply]
  let g := CodimOne.generic (pLine K) (L.j ⁻¹ᵁ U.val)
  have hk : RingHom.ker (g.comp e) = RingHom.ker e := by
    ext x
    rw [RingHom.mem_ker,RingHom.mem_ker,RingHom.comp_apply]
    exact ⟨fun h => CodimOne.generic_injective (L.j ⁻¹ᵁ U.val)
        (h.trans g.map_zero.symm),
      fun h => by rw [h,map_zero]⟩
  have hp : ((E i).ideal U).IsPrime := by
    rw [← he,← hk]
    exact (PrimeSpectrum.comap (g.comp e) ⟨⊥,Ideal.isPrime_bot⟩).isPrime
  refine ⟨hp,?_⟩
  intro h
  have hη : genericPoint (pLine K) ∈ L.j ⁻¹ᵁ U.val :=
    ((genericPoint_spec (pLine K)).mem_open_set_iff (L.j ⁻¹ᵁ U.val).isOpen).mpr
      (by simpa using hn)
  let p : U.val := ⟨L.j (genericPoint (pLine K)),hη⟩
  have hi : p.val ∈ (E i).support := by
    change p.val ∈ ((E i).support : Set X)
    rw [D.support_range i]
    exact ⟨genericPoint (pLine K),rfl⟩
  exact generic_avoids r D neg ne ((CodimOne.support_iff (E j) U p).mpr
    (h.trans ((CodimOne.support_iff (E i) U p).mp hi)))

/-- Injectivity on an affine that trivializes the restricted ideal of
one component. No coordinates of the other components are needed. -/
theorem injective_in_chart (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j)
    (U : X.affineOpens) (hU : (Y i).InChart U.val) :
    Function.Injective ((left (E i) (E j)).app U.val) := by
  let L := Y i
  let I := E i
  let J := E j
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : (cycleTwist J F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F
  obtain ⟨a⟩ := source_iso D i j
  by_cases hn : Nonempty (L.j ⁻¹ᵁ U.val)
  · obtain ⟨hp,hne⟩ := affine_prime_distinct r D neg ne U hn
    obtain ⟨g,hg⟩ := L.generator U hU (-M.entry i j)
    let z := (sectionsIso a U.val).symm g
    have hz (x : Γ(source I J,U.val)) : ∃ c : Γ(X,U.val), x = c • z := by
      obtain ⟨c,hc⟩ := hg (sectionsIso a U.val x)
      refine ⟨c,(sectionsIso a U.val).injective ?_⟩
      change sectionsIso a U.val x = sectionsIso a U.val (c • (sectionsIso a U.val).symm g)
      rw [hc,map_smul,LinearEquiv.apply_symm_apply]
    obtain ⟨t,ht⟩ := quotient_onto I (cycleTwist J F) U z
    let b : Γ(X,U) := ExactSections.onRing (cycleTwistι J F) U.val t
    have hb : (left I J).app U.val z = (quotientπ I F).app U.val b := by
      rw [← ht,left_apply]
      rfl
    have hbne : b ∉ I.ideal U := by
      intro hbi
      have hzero : (left I J).app U.val z = 0 := hb.trans ((quotient_zero I U b).mpr hbi)
      apply hne
      intro d hd
      obtain ⟨s,hs⟩ := (ideal_value J U d).mpr hd
      obtain ⟨c,hc⟩ := hz ((quotientπ I (cycleTwist J F)).app U.val s)
      have h := congrArg ((left I J).app U.val) hc
      rw [left_apply,hs,Scheme.Modules.Hom.app_smul,hzero,smul_zero] at h
      exact (quotient_zero I U d).mp h
    change Function.Injective (ExactSections.onRing (left I J) U.val)
    apply LinearMap.ker_eq_bot.mp
    apply le_antisymm ?_ bot_le
    intro x hx
    change (left I J).app U.val x = 0 at hx
    obtain ⟨c,hc⟩ := hz x
    rw [hc,Scheme.Modules.Hom.app_smul,hb,← Scheme.Modules.Hom.app_smul] at hx
    change (quotientπ I F).app U.val (c*b) = 0 at hx
    have hci : c ∈ I.ideal U :=
      (hp.mem_or_mem ((quotient_zero I U (c*b)).mp hx)).resolve_right hbne
    have hc0 : L.j.app U.val c = 0 := by
      change (L.j.app U.val).hom c = 0
      apply RingHom.mem_ker.mp
      rw [← L.j.ker_apply,D.ideal i]
      exact hci
    apply (Submodule.mem_bot _).mpr
    apply (sectionsIso a U.val).injective
    rw [hc,map_smul,map_zero]
    apply L.value_ext
    intro p
    have heval : L.evaluation c p = 0 :=
      (congrArg (fun t : Γ(pLine K,L.patch U.val) =>
        HomogeneousLocalization.val
          ((show (ProjectiveSpectrum.Proj.structureSheaf (polyGrading K 1)).obj.obj
            (op (L.patch U.val)) from t).val p)) hc0).trans
        (HomogeneousLocalization.val_zero (𝒜 := polyGrading K 1)
          (x := p.val.asHomogeneousIdeal.toIdeal.primeCompl))
    calc
      L.value (-M.entry i j) U.val (c • sectionsIso a U.val z) p =
          L.evaluation c p * L.value (-M.entry i j) U.val
            (sectionsIso a U.val z) p := L.value_smul c _ p
      _ = 0 := by rw [heval, zero_mul]
      _ = L.value (-M.entry i j) U.val 0 p := rfl
  · intro x y _
    apply (sectionsIso a U.val).injective
    -- The trace is empty, so the two value functions agree vacuously.
    exact Subtype.ext (funext fun p => False.elim (hn ⟨p⟩))

/-- Every point has an affine neighborhood inside a given ambient
 affine whose trace on ONE embedded line lies in a standard chart. -/
theorem small_affine_chart (L : EmbeddedLine ρ f) (U : X.affineOpens) (x : U.val) :
    ∃ W : X.affineOpens, W.val ≤ U.val ∧ x.val ∈ W.val ∧ L.InChart W.val := by
  classical
  letI : IsClosedImmersion L.j := L.closed
  have hchart : (⨆ k : Fin 2, LineCoordinates.chart K k) = ⊤ :=
    Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 1
  have h : ∃ k : Fin 2, x.val ∉ L.j '' ((LineCoordinates.chart K k : Set (pLine K))ᶜ) := by
    by_cases hx : x.val ∈ Set.range L.j
    · obtain ⟨p,hp⟩ := hx
      have hm : p ∈ (⨆ k : Fin 2, LineCoordinates.chart K k) := hchart.ge (Set.mem_univ _)
      obtain ⟨k,hk⟩ := Opens.mem_iSup.mp hm
      refine ⟨k,?_⟩
      rintro ⟨q,hq,e⟩
      have eq := L.j.isClosedEmbedding.injective (e.trans hp.symm)
      rw [eq] at hq
      exact hq hk
    · exact ⟨0,fun h => hx (by obtain ⟨p,_,hp⟩ := h; exact ⟨p,hp⟩)⟩
  obtain ⟨k,hk⟩ := h
  let C := L.j '' ((LineCoordinates.chart K k : Set (pLine K))ᶜ)
  have hc : IsClosed C := L.j.isClosedMap _
    (LineCoordinates.chart K k).isOpen.isClosed_compl
  let T : X.Opens := ⟨Cᶜ,hc.isOpen_compl⟩
  let W : X.Opens := U.val ⊓ T
  have hxW : x.val ∈ W := ⟨x.property,hk⟩
  let xW : W := ⟨x.val,hxW⟩
  have hxU : (xW : X) ∈ U.val := x.property
  obtain ⟨s,hs,hxs⟩ := U.property.exists_basicOpen_le xW hxU
  refine ⟨X.affineBasicOpen s,hs.trans inf_le_left,hxs,?_⟩
  refine ⟨⟨MvPolynomial.X k,Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 k⟩,?_⟩
  intro p hp
  change p ∈ LineCoordinates.chart K k
  by_contra hn
  exact (hs hp).2 ⟨p,hn,rfl⟩

/-- Affine injectivity is independent of the existence of LineOpens. -/
theorem injective_affine (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) (U : X.affineOpens) :
    Function.Injective ((left (E i) (E j)).app U.val) := by
  intro x y h
  apply TopCat.Presheaf.IsSheaf.section_ext (source (E i) (E j)).isSheaf
  intro p hp
  obtain ⟨W,hw,hpW,hchart⟩ := small_affine_chart (Y i) U ⟨p,hp⟩
  refine ⟨W.val,hw,hpW,?_⟩
  apply injective_in_chart r D neg ne W hchart
  rw [app_res,app_res,h]

include hcoh in
/-- The intrinsic short exact sequence on X. The cover used here may be
any two-affine cover, with arbitrary traces on the projective lines. -/
theorem short_exact (r : ExceptionalFamily f E) (D : CartierConfiguration Y E M)
    (neg : ∀ i, M.entry i i ≤ -2) {i j : ι} (ne : i ≠ j) (V : Cover X) :
    Nonempty (NormalSequence (source (E i) (E j)) (middle (E i)) (target (E i) (E j))) := by
  let F := structureModule X
  letI : F.IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent F
  letI : (cycleTwist (E j) F).IsQuasicoherent :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple (E j) 1 F
  letI : (source (E i) (E j)).IsQuasicoherent := by
    change (cycleQuotient (E i) (cycleTwist (E j) F)).IsQuasicoherent
    infer_instance
  letI : (middle (E i)).IsQuasicoherent := by
    change (cycleQuotient (E i) F).IsQuasicoherent
    infer_instance
  letI : (target (E i) (E j)).IsQuasicoherent := by
    change (cycleQuotient (E i ⊔ E j) F).IsQuasicoherent
    infer_instance
  have l : ExactSections (left (E i) (E j)) (right (E i) (E j)) V.U :=
    ⟨injective_affine r D neg ne ⟨V.U,V.affineU⟩,exact_right (E i) (E j) ⟨V.U,V.affineU⟩⟩
  have h : ExactSections (left (E i) (E j)) (right (E i) (E j)) V.V :=
    ⟨injective_affine r D neg ne ⟨V.V,V.affineV⟩,exact_right (E i) (E j) ⟨V.V,V.affineV⟩⟩
  let z := V.composite_zero l h
  exact ⟨⟨left (E i) (E j),right (E i) (E j),z,V.short_exact l h z⟩⟩

end IntrinsicIntersection
end QHD.StacksBridge

#print axioms QHD.StacksBridge.IntrinsicIntersection.exact_right
#print axioms QHD.StacksBridge.IntrinsicIntersection.injective_affine
#print axioms QHD.StacksBridge.IntrinsicIntersection.short_exact
