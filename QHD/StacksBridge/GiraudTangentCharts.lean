import QHD.StacksBridge.GiraudTangentLifting
import QHD.StacksBridge.PuncturedWedge
import QHD.StacksBridge.AffineTangent

/-! # The initial bound and restriction of vector fields on the resolution -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.TangentLift

open QHD.Numerical QHD.Log OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 300000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] [Algebra K A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {U W : X.Opens}

abbrev pull (f : X ⟶ Spec (.of A)) (U : X.Opens) : A →+* Γ(X,U) :=
  (scalars X U).comp (baseRingHom A f)

theorem pull_res (f : X ⟶ Spec (.of A)) (h : W ≤ U) (a : A) :
    X.presheaf.map (homOfLE h).op (pull f U a) = pull f W a := by
  change X.presheaf.map (homOfLE h).op
    (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (baseRingHom A f a)) = _
  rw [← CommRingCat.comp_apply,← Functor.map_comp] <;> rfl

variable [IsIntegral X] [IsLocalRing A]

include K in
theorem chart_fractions (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (P : X.affineOpens) [Nonempty P.val] (G : ∀ i, ComponentEquation E i P)
    (nz : ∀ i, (G i).x ≠ 0) : Fractions (pull f P.val) := by
  have off : (∏ i, (G i).x) ∉ (⊥ : Ideal Γ(X,P.val)) := by
    exact fun h => (Finset.prod_ne_zero_iff.mpr fun i _ => nz i) (Ideal.mem_bot.mp h)
  intro z
  obtain ⟨a,b,hb,ha⟩ :=
    Wedge.fractions_away (K := K) r iso G ⊥ Ideal.isPrime_bot off z
  exact ⟨a,b,fun e => hb (Ideal.mem_bot.mpr e),ha.symm.trans (mul_comm _ _)⟩

include K in
theorem chart_injective [IsDomain A] (r : ExceptionalFamily f E)
    (iso : IsIso (f ∣_ puncturedSpectrum A)) (P : X.affineOpens) [Nonempty P.val]
    (G : ∀ i, ComponentEquation E i P) (nz : ∀ i, (G i).x ≠ 0) :
    Function.Injective (pull f P.val) := by
  obtain ⟨z,hz⟩ := point_of_prime P.property
    (⟨⊥,Ideal.isPrime_bot⟩ : PrimeSpectrum Γ(X,P.val))
  have mem : f z.val ∈ puncturedSpectrum A := by
    change f z.val ∉ ({IsLocalRing.closedPoint A} : Set (PrimeSpectrum A))
    intro he
    have hs : z.val ∈ ((∏ i, E i).support : Set X) := by rw [r.support]; exact he
    rw [support_product_eq_iUnion E] at hs
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hs
    have h := (support_iff (E i) P z).mp hi (((G i).ideal _).mpr (dvd_refl _))
    rw [hz] at h
    exact nz i (Ideal.mem_bot.mp h)
  letI : IsIso (f.stalkMap z.val) := Wedge.stalk_iso f (puncturedSpectrum A) iso z.val mem
  intro a b hab
  have h := congrArg (X.presheaf.germ P.val z.val z.property) hab
  change X.presheaf.germ P.val z.val z.property (Wedge.baseSection (K := K) f P.val a) =
    X.presheaf.germ P.val z.val z.property (Wedge.baseSection (K := K) f P.val b) at h
  rw [Wedge.pull_germ,Wedge.pull_germ] at h
  exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).injective
    ((germ_injective_of_isIntegral (Spec (.of A)) (f z.val) (U := ⊤) trivial)
      ((ConcreteCategory.bijective_of_isIso (f.stalkMap z.val)).injective h))

theorem chart_initial [IsDomain A] [LocallyOfFiniteType f] [CharZero K]
    (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (P : X.affineOpens) [Nonempty P.val] (G : ∀ i, ComponentEquation E i P)
    (nz : ∀ i, (G i).x ≠ 0) (D : Derivation K A A) :
    letI := sectionAlgebra (algebraMap K A) f P.val
    ∃ n : ℕ, ∀ t : ℕ, n ≤ t → ∃ d,
      Scaled (pull f P.val) D (fun i => (G i).x) (fun _ => (t : ℤ)) d := by
  letI := sectionAlgebra (algebraMap K A) f P.val
  have ft : (pull f P.val).FiniteType :=
    (f.finiteType_appLE (isAffineOpen_top (Spec (.of A))) P.property le_top).comp
      (RingHom.FiniteType.of_surjective (Scheme.ΓSpecIso (.of A)).inv.hom
        (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2)
  refine TangentLift.initial (pull f P.val) (chart_injective (K := K) r iso P G nz)
    (chart_fractions (K := K) r iso P G nz) (fun _ => rfl) ft (fun i => (G i).x) ?_ D
  intro p hp off z
  obtain ⟨a,b,hb,ha⟩ := Wedge.fractions_away (K := K) r iso G p hp off z
  exact ⟨a,b,hb,ha.symm.trans (mul_comm _ _)⟩

/-- The actual tangent sheaf and its action on an arbitrary open. -/
abbrev tangent (K : Type u) [Field K] [Algebra K A] (f : X ⟶ Spec (.of A)) :=
  tangentSheaf (resolutionOver (algebraMap K A) f)

abbrev act (K : Type u) [Field K] [Algebra K A] (f : X ⟶ Spec (.of A)) (U : X.Opens) :=
  letI := sectionAlgebra (algebraMap K A) f U
  Tangent.action (algebraMap K A) f (sectionAlgebra_overBase (algebraMap K A) f U)

theorem act_res (h : W ≤ U) (t : Γ(tangent K f,U)) (z : Γ(X,U)) :
    X.presheaf.map (homOfLE h).op (act K f U t z) =
      act K f W (res (tangent K f) h t) (X.presheaf.map (homOfLE h).op z) := by
  letI := sectionAlgebra (algebraMap K A) f U
  letI := sectionAlgebra (algebraMap K A) f W
  exact Tangent.action_restricts (algebraMap K A) f h
    (sectionAlgebra_overBase (algebraMap K A) f U)
    (sectionAlgebra_overBase (algebraMap K A) f W) t z

theorem act_bijective [(structureModule X).IsCoherent] (K : Type u) [Field K] [Algebra K A]
    (f : X ⟶ Spec (.of A)) [(resolutionOver (algebraMap K A) f).relativeDifferentials.IsQuasicoherent]
    (hu : IsAffineOpen U) : Function.Bijective (act K f U) := by
  letI := sectionAlgebra (algebraMap K A) f U
  exact Tangent.action_bijective (algebraMap K A) f
    (sectionAlgebra_overBase (algebraMap K A) f U) hu

theorem restrict_base (h : W ≤ U) (D : Derivation K A A) (t : Γ(tangent K f,U))
    (s : Γ(X,U)) (ht : ∀ a, act K f U t (pull f U a) = s * pull f U (D a)) (a : A) :
    act K f W (res (tangent K f) h t) (pull f W a) =
      X.presheaf.map (homOfLE h).op s * pull f W (D a) := by
  have e := congrArg (X.presheaf.map (homOfLE h).op) (ht a)
  rw [act_res,pull_res] at e
  have eq := (X.presheaf.map (homOfLE h).op).hom.map_mul s (pull f U (D a))
  refine e.trans (eq.trans ?_)
  exact congrArg (X.presheaf.map (homOfLE h).op s * ·) (pull_res f h (D a))

variable [(resolutionOver (algebraMap K A) f).relativeDifferentials.IsQuasicoherent]

/-- Global sections are determined by their action on base functions. -/
theorem faithful_on_cover [(structureModule X).IsCoherent] (V : Cover X)
    (hu : Fractions (pull f V.U)) (hv : Fractions (pull f V.V))
    [Nonempty V.U] [Nonempty V.V]
    {s t : Γ(tangent K f,⊤)}
    (eq : ∀ a, act K f ⊤ s (pull f ⊤ a) = act K f ⊤ t (pull f ⊤ a)) : s = t := by
  have local_eq (U : X.Opens) (aff : IsAffineOpen U) [Nonempty U]
      (frac : Fractions (pull f U)) :
      res (tangent K f) (le_top : U ≤ ⊤) s = res (tangent K f) le_top t := by
    letI := sectionAlgebra (algebraMap K A) f U
    apply (act_bijective K f aff).1
    apply TangentLift.unique frac
    intro a
    have e := congrArg (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) (eq a)
    rw [act_res,act_res,pull_res] at e
    exact e
  exact OpenCech.unique (tangent K f) V.covers s t
    (local_eq V.U V.affineU hu) (local_eq V.V V.affineV hv)

/-- Glue the unscaled lifts, using birationality again on the intersection. -/
theorem glue_lifts [(structureModule X).IsCoherent] (V : Cover X) [Nonempty V.over]
    (aff : IsAffineOpen V.over) (frac : Fractions (pull f V.over))
    (D : Derivation K A A) (s : Γ(tangent K f,V.U)) (t : Γ(tangent K f,V.V))
    (hs : ∀ a, act K f V.U s (pull f V.U a) = pull f V.U (D a))
    (ht : ∀ a, act K f V.V t (pull f V.V a) = pull f V.V (D a)) :
    ∃ w : Γ(tangent K f,⊤), ∀ a, act K f ⊤ w (pull f ⊤ a) = pull f ⊤ (D a) := by
  letI := sectionAlgebra (algebraMap K A) f V.over
  have agree : res (tangent K f) V.l s = res (tangent K f) V.r t := by
    apply (act_bijective K f aff).1
    apply TangentLift.unique frac
    intro a
    have el := restrict_base V.l D s 1 (fun b => by rw [hs,one_mul]) a
    have er := restrict_base V.r D t 1 (fun b => by rw [ht,one_mul]) a
    have ml : X.presheaf.map (homOfLE V.l).op 1 = 1 :=
      (X.presheaf.map (homOfLE V.l).op).hom.map_one
    have mr : X.presheaf.map (homOfLE V.r).op 1 = 1 :=
      (X.presheaf.map (homOfLE V.r).op).hom.map_one
    rw [el,er,ml,mr]
  obtain ⟨w,hw,_⟩ := OpenCech.glue (tangent K f) V.covers s t agree
  refine ⟨w,?_⟩
  intro a
  letI : Nonempty V.U := by
    obtain ⟨z⟩ := ‹Nonempty V.over›
    exact ⟨⟨z.val,V.l z.property⟩⟩
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X,trivial⟩⟩
  apply generic_injective (X := X) ⊤
  rw [← generic_res (X := X) (le_top : V.U ≤ ⊤) (act K f ⊤ w _),
    ← generic_res (X := X) (le_top : V.U ≤ ⊤) (pull f ⊤ (D a)),act_res,pull_res,pull_res]
  rw [show res (tangent K f) (le_top : V.U ≤ ⊤) w = s from hw,hs]

end QHD.StacksBridge.TangentLift
