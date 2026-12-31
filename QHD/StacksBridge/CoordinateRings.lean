import QHD.StacksBridge.PolarizationTwists

/-! # The coordinate algebra of a standard open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Stacks.Ample Stacks.ProjectiveFromSections
open Stacks.Cohomology.FormalFunctions (baseRingHom)
open scoped TensorProduct

universe u

namespace QHD.StacksBridge.Noether

open SurfaceRR OpenCech OpenCech.CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 420000

variable {K : Type u} [Field K] {X : Scheme.{u}} [IsIntegral X]
  {L : X.Modules} [IsInvertibleModule X L] {ι : Type*} {s : ι → Γ(L, ⊤)}
  {U V W : X.Opens}

def sectionScalar (p : X ⟶ Spec (.of K)) (V : X.Opens) : K →+* Γ(X,V) :=
  (scalars X V).comp (baseRingHom K p)

theorem sectionScalar_eq (p : X ⟶ Spec (.of K)) (V : X.Opens) (k : K) :
    sectionScalar p V k = p.appLE ⊤ V le_top ((Scheme.ΓSpecIso (.of K)).inv k) := rfl

variable [Algebra K X.functionField] {p : X ⟶ Spec (.of K)}
  {a : ι → X.functionField}

def functionMap (hp : Coefficients (RingHom.id K) p) (V : X.Opens) [Nonempty V] :
    letI := (sectionScalar p V).toAlgebra
    Γ(X,V) →ₐ[K] X.functionField :=
  letI := (sectionScalar p V).toAlgebra
  { generic X V with commutes' := fun k => constants hp V k }

/-- In the trivialization at the generic point the subalgebra cut out
by the ratios is exactly the image of the chart's ring of functions. -/
theorem coordinate_mem (hp : Coefficients (RingHom.id K) p)
    (hs : ChartGenerators p s) (ha : RationalLabels s a) (i : ι)
    [Nonempty (nvCover s i)] (z : X.functionField) :
    z ∈ coordinateAlgebra (Submodule.span K (Set.range a)) (a i)⁻¹ ↔
      ∃ r : Γ(X,nvCover s i), generic X (nvCover s i) r = z := by
  let V := nvCover s i
  letI := (sectionScalar p V).toAlgebra
  let g := functionMap hp V
  let A := Submodule.span K (Set.range a)
  let B := coordinateAlgebra A (a i)⁻¹
  have hb : B ≤ g.range := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨t, ht, rfl⟩
    change (a i)⁻¹ * t ∈ g.range
    have h : A ≤ g.range.toSubmodule.comap (LinearMap.mulLeft K (a i)⁻¹) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨ratio s i j, ha.2 i inferInstance j⟩
    exact h ht
  have h : B.toSubring.comap (generic X V) = ⊤ := by
    apply hs.2.2 i
    · intro r
      obtain ⟨k, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2 r
      change generic X V (sectionScalar p V k) ∈ B
      exact (show g (algebraMap K Γ(X,V) k) ∈ B by rw [g.commutes]; exact B.algebraMap_mem k)
    · intro j
      change generic X V (ratio s i j) ∈ B
      rw [ha.2 i _ j]
      exact Algebra.subset_adjoin (scale_mem _ (show a j ∈ A from
        Submodule.subset_span (Set.mem_range_self j)))
  exact ⟨fun hz => hb hz, by rintro ⟨r, rfl⟩; exact h.ge (show r ∈ (⊤ : Subring Γ(X,V)) from trivial)⟩

/-- Rational values of the sections of a bundle on the affine opens.
The only structure needed on the values is a vector space over the
function field. -/
def Displays (p : X ⟶ Spec (.of K)) (F : X.Modules) {M : Type u}
    [AddCommGroup M] [Module K M] [Module X.functionField M]
    (v : ∀ (U : X.Opens) [Nonempty U], localH p F U →ₗ[K] M) : Prop :=
  (∀ (U : X.Opens) [Nonempty U], Function.Injective (v U)) ∧
  (∀ (U : X.Opens) [Nonempty U], ∀ (V : X.Opens) [Nonempty V], ∀ h : V ≤ U,
    ∀ z : localH p F U,
      v V (OpenCech.restrict (RingHom.id K) p F h z) = v U z) ∧
  ∀ (U : X.Opens) [Nonempty U], ∀ c : Γ(X,U), ∀ z : Γ(F,U),
    v U (show Γ(F,U) from c • z) = generic X U c • v U z

theorem read_frames {F : X.Modules} {M : Type u}
    [AddCommGroup M] [Module K M] [Module X.functionField M]
    {v : ∀ (U : X.Opens) [Nonempty U], localH p F U →ₗ[K] M}
    (hv : Displays p F v) {β : Type*} (D : β → X.Opens) (hD : ∀ i, Nonempty (D i)) :
    WeightedFrames p F D (fun i => LinearMap.range (@v (D i) (hD i))) (fun _ _ => 1) := by
  let e (i : β) := LinearEquiv.ofInjective (@v (D i) (hD i)) (by letI := hD i; exact hv.1 (D i))
  refine ⟨fun i => (e i).symm, ?_⟩
  intro i j r t W hW hi hj c
  letI := hD i
  letI := hD j
  have val (k : β) (z : LinearMap.range (@v (D k) (hD k))) :
      @v (D k) (hD k) ((e k).symm z) = z.val :=
    congrArg Subtype.val ((e k).apply_symm_apply z)
  letI : Nonempty W := hW
  let ri : localH p F W :=
    OpenCech.restrict (RingHom.id K) p F hi ((e i).symm r)
  let tj : localH p F W :=
    OpenCech.restrict (RingHom.id K) p F hj ((e j).symm t)
  let ct : localH p F W := (show Γ(F,W) from c • (show Γ(F,W) from tj))
  have hr : v W ri = r.val :=
    (hv.2.1 (D i) W hi ((e i).symm r)).trans (val i r)
  have ht : v W tj = t.val :=
    (hv.2.1 (D j) W hj ((e j).symm t)).trans (val j t)
  have hc : v W ct = (generic X W c * (1 : X.functionField)) • t.val :=
    calc
      v W ct = generic X W c • v W tj :=
        hv.2.2 W c (show Γ(F,W) from tj)
      _ = generic X W c • t.val :=
        congrArg (fun z : M => generic X W c • z) ht
      _ = _ := congrArg (fun a : X.functionField => a • t.val) (mul_one _).symm
  have hframe : ri = ct ↔ r.val = (generic X W c * (1 : X.functionField)) • t.val :=
    ⟨fun h => hr.symm.trans ((congrArg (v W) h).trans hc),
      fun h => (hv.1 W) (hr.trans (h.trans hc.symm))⟩
  exact hframe

def unitValues (hp : Coefficients (RingHom.id K) p) (U : X.Opens) [Nonempty U] :
    localH p (unit X) U →ₗ[K] X.functionField := by
  letI := (sectionScalar p U).toAlgebra
  exact (functionMap hp U).toLinearMap

theorem unit_display (hp : Coefficients (RingHom.id K) p) :
    Displays p (unit X) (M := X.functionField) (unitValues hp) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U hU
    exact generic_injective (X := X) U
  · intro U hU V hV h z
    exact generic_res (X := X) h z
  · intro U hU c z
    exact map_mul (generic X U) c z

theorem coordinate_frames_of_generators [Finite ι] (hp : Coefficients (RingHom.id K) p)
    (hs : ChartGenerators p s) (ha : RationalLabels s a) :
    CoordinateFrames p L (Submodule.span K (Set.range a)) := by
  obtain ⟨b, j, hj, hn, hb⟩ := finite_nonzero_labels a
  let D (x : ↥b) := nvCover s (j x)
  have hD (x : ↥b) : Nonempty (D x) := (ha.1 (j x)).mp (by rw [hj]; exact hn x)
  refine ⟨b, fun x => (a (j x))⁻¹, D, label_span hj hb, ?_, ?_, fun d => ?_⟩
  · intro x
    have hax : a (j x) ≠ 0 := by rw [hj x]; exact hn x
    rw [← hj x, mul_inv_cancel₀ hax]
  · refine top_le_iff.mp fun y _ => Opens.mem_iSup.mpr ?_
    obtain ⟨i, hi⟩ := hs.1 y
    let x : ↥b := ⟨a i, hb i ((ha.1 i).mpr ⟨⟨y, hi⟩⟩)⟩
    have h : a (j x) = a i := hj x
    exact ⟨x, (label_support ha (i := i) (j := j x) (k := j x) (by rw [h]) hi).1⟩
  · have f := read_frames (unit_display hp) D hD
    have eq : (fun x => LinearMap.range (letI := hD x; unitValues hp (D x))) =
        (fun x => (coordinateAlgebra (Submodule.span K (Set.range a)) (a (j x))⁻¹).toSubmodule) := by
      funext x
      letI : Nonempty (nvCover s (j x)) := hD x
      exact Submodule.ext fun z => (coordinate_mem hp hs ha (j x) z).symm
    rw [eq] at f
    obtain ⟨e, he⟩ := frames_read hD (frames_power ha f j (fun _ => le_rfl) d)
    refine ⟨e, fun x y r t => ?_⟩
    have hw : ((a (j x))⁻¹ * y.val) ^ d = ((a (j x))⁻¹ * a (j y)) ^ d := by rw [hj y]
    rw [hw]
    exact he x y r t

end QHD.StacksBridge.Noether
