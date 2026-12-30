import QHD.StacksBridge.DegreeZeroLifting
import QHD.GoodCharacteristic.EnoughScalars

/-! # A single section generating on every exceptional curve -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech.Pluri
open QHD.Numerical QHD.Geometry QHD.Log
open CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 340000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {V : Cover X} {U W : X.affineOpens} {F G L J : X.Modules}

theorem avoid_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K (Fintype.card ι))
    {P : Type u} [AddCommGroup P] [Module K P]
    {T : ι → Type u} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (p : ∀ i, P →ₗ[K] T i) (h : ∀ i, ∃ s, p i s ≠ 0) : ∃ s, ∀ i, p i s ≠ 0 := by
  classical
  suffices hs : ∀ I : Finset ι, ∃ s, ∀ i ∈ I, p i s ≠ 0 by
    obtain ⟨s,e⟩ := hs Finset.univ
    exact ⟨s,fun i => e i (Finset.mem_univ _)⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i I hi ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := h i
    have ex (j : ι) : ∃ a : K, ∀ b : K, p j t ≠ 0 → p j (s + b • t) = 0 → b = a := by
      by_cases he : ∃ a : K, p j (s + a • t) = 0
      · obtain ⟨a,ha⟩ := he
        refine ⟨a,fun b hn hb => smul_left_injective K hn ?_⟩
        rw [map_add,map_smul] at ha hb
        exact add_left_cancel (hb.trans ha.symm)
      · exact ⟨0,fun b _ hb => (he ⟨b,hb⟩).elim⟩
    choose a ha using ex
    obtain ⟨b,hb⟩ := hK (Finset.univ.image a) (by
      calc
        _ ≤ (Finset.univ : Finset ι).card := Finset.card_image_le
        _ = Fintype.card ι := Finset.card_univ)
    refine ⟨s + b • t,?_⟩
    intro j hj hz
    by_cases hn : p j t = 0
    · rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ht hn
      · rw [map_add,map_smul,hn,smul_zero,add_zero] at hz
        exact hs j hj hz
    · exact hb (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,(ha j b hn hz).symm⟩)

theorem avoid [Infinite K] {P : Type u} [AddCommGroup P] [Module K P]
    {T : ι → Type u} [∀ i, AddCommGroup (T i)] [∀ i, Module K (T i)]
    (p : ∀ i, P →ₗ[K] T i) (h : ∀ i, ∃ s, p i s ≠ 0) : ∃ s, ∀ i, p i s ≠ 0 :=
  avoid_of_enoughScalars (QHD.GoodCharacteristic.enoughScalars_of_infinite _) p h

def Generates (E : ι → X.IdealSheafData) (s : Γ(F,⊤)) : Prop :=
  ∀ (U : X.affineOpens) (i : ι) (g : ComponentEquation E i U) (v : Γ(F,U.val)),
    ∃ (a : Γ(X,U.val)) (w : Γ(F,U.val)), v = a • res F le_top s + g.x • w

variable [(structureModule X).IsCoherent] [F.IsCoherent]

theorem branch_generator (i : ι) (o : ComponentTwists Y E M (structureModule X) 0)
    (b : ComponentTwists Y E M F 0) (s : fieldH ρ f 0 (twisted E F 0))
    (hs : restriction ρ f E F 0 (basisCycle i) s ≠ 0)
    (U : X.affineOpens) (z : Γ(onComponent E F 0 i,U.val)) :
    ∃ a : Γ(X,U.val), z = a • (toBranch E F i).app U.val (atOpen ρ f _ U.val s) := by
  let O := structureModule X
  obtain ⟨u⟩ := o 0 i le_rfl
  obtain ⟨v⟩ := b 0 i le_rfl
  let e := u ≪≫ v.symm
  let y := fieldMap ρ f 0 e.hom (restriction ρ f E O 0 (basisCycle i) (oneSection ρ f E))
  letI := (components_finite_of_p1 ρ f E b.restrictions 0 i le_rfl).1
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := K) _ hs).mp (dim_one b i) y
  have he : sectionsIso e U.val ((toBranch E O i).app U.val
      (atOpen ρ f _ U.val (oneSection ρ f E))) =
      scalars X U.val (baseRingHom A f (ρ c)) •
        (toBranch E F i).app U.val (atOpen ρ f _ U.val s) := by
    have h := congrArg (atOpen ρ f (onComponent E F 0 i) U.val) hc
    unfold y at h
    rw [map_smul,project_on,atOpen_map,project_on] at h
    exact h.symm
  obtain ⟨z',hz'⟩ := (sectionsIso e U.val).surjective z
  obtain ⟨t,ht⟩ := branch_onto E O i U z'
  let a : Γ(X,U.val) := sectionsIso (origin E O) U.val t
  let t0 : Γ(twisted E O 0,U.val) :=
    atOpen ρ f _ U.val (oneSection ρ f E)
  have ht0 : sectionsIso (origin E O) U.val t0 = (1 : Γ(X,U.val)) :=
    one_on (ρ := ρ) (f := f) (E := E) U.val
  have et : t = a • t0 := by
    apply (sectionsIso (origin E O) U.val).injective
    rw [map_smul,ht0]
    exact (mul_one a).symm
  change sectionsIso e U.val ((toBranch E O i).app U.val t0) = _ at he
  refine ⟨a * scalars X U.val (baseRingHom A f (ρ c)),?_⟩
  rw [← hz',← ht,et,Scheme.Modules.Hom.app_smul,map_smul,he,mul_smul]

theorem generates (o : ComponentTwists Y E M (structureModule X) 0)
    (b : ComponentTwists Y E M F 0) (s : fieldH ρ f 0 (twisted E F 0))
    (hs : ∀ i, restriction ρ f E F 0 (basisCycle i) s ≠ 0) :
    Generates E (sectionsIso (origin E F) ⊤ (atZero ρ f _ s)) := by
  intro U i g v
  let e := sectionsIso (origin E F) U.val
  let z := e.symm v
  let p := ExactSections.onRing (toBranch E F i) U.val
  obtain ⟨a,ha⟩ := branch_generator i o b s (hs i) U (p z)
  let y : Γ(twisted E F 0,U.val) := atOpen ρ f _ U.val s
  have he : p (z - a • y) = 0 := by
    rw [map_sub,map_smul]
    exact sub_eq_zero.mpr ha
  obtain ⟨w,hw⟩ := multiple_of_zero i g _ he
  refine ⟨a,e w,?_⟩
  have eq : z = a • y + g.x • w := by rw [hw]; abel
  have step := congrArg e eq
  rw [map_add,map_smul,map_smul,show e z = v from e.apply_symm_apply _] at step
  rw [← sectionsIso_res]
  exact step

variable [IsLocalRing A] [IsNoetherianRing A]
theorem exists_generator_of_enoughScalars [IsProper f] [IsIntegral X] [IsLocallyNoetherian X]
    (hK : QHD.GoodCharacteristic.EnoughScalars K (Fintype.card ι))
    (r : ExceptionalFamily f E) (hr : M.RationalNumerical)
    (o : ComponentTwists Y E M (structureModule X) 0) (b : ComponentTwists Y E M F 0) :
    ∃ s : Γ(F,⊤), Generates E s := by
  obtain ⟨s,hs⟩ := avoid_of_enoughScalars hK (T := fun i => fieldH ρ f 0 (onComponent E F 0 i))
    (fun i => restriction ρ f E F 0 (basisCycle i)) (lifted r hr b)
  exact ⟨_,generates o b s hs⟩

theorem exists_generator [Infinite K] [IsProper f] [IsIntegral X] [IsLocallyNoetherian X]
    (r : ExceptionalFamily f E) (hr : M.RationalNumerical)
    (o : ComponentTwists Y E M (structureModule X) 0) (b : ComponentTwists Y E M F 0) :
    ∃ s : Γ(F,⊤), Generates E s :=
  exists_generator_of_enoughScalars (QHD.GoodCharacteristic.enoughScalars_of_infinite _) r hr o b

end QHD.StacksBridge.OpenCech.Pluri
