import QHD.StacksBridge.ProjectivePatching
import QHD.StacksBridge.SectionsAtZero
import QHD.StacksBridge.GiraudNoether
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import Mathlib.LinearAlgebra.Isomorphisms

/-! # From compatible local representatives to actual sections

Use the sheaf condition on the (possibly redundant) finite family of
standard opens. The global map is constructed by gluing, and its kernel
and surjectivity follow from the two homogeneous patching statements.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u v w

namespace QHD.StacksBridge.Noether

open OpenCech

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 300000

variable {K : Type u} [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
  (F : X.Modules) {ι : Type w} (U : ι → X.Opens)

abbrev localH (V : X.Opens) := fieldSections (RingHom.id K) p F V

def matching (s : ∀ i, localH p F (U i)) : Prop :=
  ∀ i j, OpenCech.restrict (RingHom.id K) p F (inf_le_left : U i ⊓ U j ≤ U i) (s i) =
    OpenCech.restrict (RingHom.id K) p F (inf_le_right : U i ⊓ U j ≤ U j) (s j)

theorem matching_global (z : surfaceH p 0 F) :
    matching p F U (fun i => atOpen (RingHom.id K) p F (U i) z) := by
  intro i j
  rw [atOpen_res, atOpen_res]

theorem glue_global (hU : iSup U = ⊤) (s : ∀ i, localH p F (U i))
    (h : matching p F U s) :
    ∃ z : surfaceH p 0 F, ∀ i, atOpen (RingHom.id K) p F (U i) z = s i := by
  let G : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨F.presheaf, F.isSheaf⟩
  have he : TopCat.Presheaf.IsCompatible G.obj U s := fun i j => h i j
  obtain ⟨z, hz, _⟩ := G.existsUnique_gluing' U ⊤ (fun i => homOfLE (le_top : U i ≤ ⊤))
    hU.ge s he
  refine ⟨(atZero (RingHom.id K) p F).symm z, fun i => ?_⟩
  change res F (le_top : U i ≤ ⊤) (atZero (RingHom.id K) p F
    ((atZero (RingHom.id K) p F).symm z)) = s i
  rw [LinearEquiv.apply_symm_apply]
  exact hz i

theorem joint_global (hU : iSup U = ⊤) {z t : surfaceH p 0 F}
    (h : ∀ i, atOpen (RingHom.id K) p F (U i) z = atOpen (RingHom.id K) p F (U i) t) :
    z = t := by
  let G : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) := ⟨F.presheaf, F.isSheaf⟩
  apply (atZero (RingHom.id K) p F).injective
  exact G.eq_of_locally_eq' U ⊤ (fun i => homOfLE (le_top : U i ≤ ⊤)) hU.ge _ _ h

theorem glue_linear (hU : iSup U = ⊤) {M : Type v} [AddCommGroup M] [Module K M]
    (e : ∀ i, M →ₗ[K] localH p F (U i)) (he : ∀ z, matching p F U (fun i => e i z)) :
    ∃ f : M →ₗ[K] surfaceH p 0 F, ∀ z i, atOpen (RingHom.id K) p F (U i) (f z) = e i z := by
  choose f hf using fun z => glue_global p F U hU _ (he z)
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ }, hf⟩
  · intro x y
    apply joint_global p F U hU
    intro i
    rw [map_add, hf, hf, hf, map_add]
  · intro r x
    change f (r • x) = r • f x
    apply joint_global p F U hU
    intro i
    rw [map_smul, hf, hf, map_smul]

variable {R : Type v} [CommRing R] [Algebra K R] {b : Finset R}
  {C D : Grid K R} {q n N : ℕ}

/-- A local description on the standard opens, before taking global sections.
The relation is tested on double intersections, including repeated indices. -/
def LocalPieces (b : Finset R) (C D : Grid K R) (q n : ℕ) : Prop :=
  ∃ (V : ↥b → X.Opens) (P : ↥b → Submodule K R)
    (e : ∀ x, P x →ₗ[K] localH p F (V x)),
    iSup V = ⊤ ∧ (∀ x z, z ∈ P x ↔ OnChart C q n x.val z) ∧
    (∀ x, Function.Surjective (e x)) ∧
    ∀ x y, ∀ z : P x, ∀ t : P y,
      OpenCech.restrict (RingHom.id K) p F (inf_le_left : V x ⊓ V y ≤ V x) (e x z) =
        OpenCech.restrict (RingHom.id K) p F (inf_le_right : V x ⊓ V y ≤ V y) (e y t) ↔
      OnOverlap D q n x.val y.val (z.val - t.val)

theorem repeated_chart {a : Finset R} (hd : Stable a b D) {x z : R} (hx : x ∈ b) :
    OnOverlap D q n x x z ↔ OnChart D q n x z := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mul_pow, ← pow_add, Nat.add_assoc] at hk
    exact ⟨k + k, hk⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [mul_pow, ← pow_add, Nat.add_assoc]
    exact raise_fraction hd hx (by omega : k ≤ k + k) hk

theorem global_piece {a : Finset R} (hd : Stable a b D) (sep : SeparatedFrom b C D N)
    (patch : PatchesFrom b C D N) (hn : N ≤ n) (data : LocalPieces p F b C D q n) :
    Nonempty (piece (C q n) (D q n) ≃ₗ[K] cohomologyOverField K p F 0) := by
  classical
  obtain ⟨V, P, e, hV, hp, onto, agree⟩ := data
  have same (x : ↥b) (z t : P x) : e x z = e x t ↔ OnChart D q n x.val (z.val - t.val) := by
    have h := (agree x x z t).trans (repeated_chart hd x.property)
    refine Iff.trans ?_ h
    constructor
    · intro he
      exact congrArg (OpenCech.restrict (RingHom.id K) p F (inf_le_left : V x ⊓ V x ≤ V x)) he
    · intro he
      have hk : V x ≤ V x ⊓ V x := le_inf le_rfl le_rfl
      have back (u : Γ(F,V x)) :
          res F hk (res F (inf_le_left : V x ⊓ V x ≤ V x) u) = u := by
        rw [QHD.StacksBridge.OpenCech.res_res]
        change F.presheaf.map (𝟙 (op (V x))) u = u
        rw [F.presheaf.map_id]
        <;> rfl
      exact (back _).symm.trans ((congrArg (fun u => res F hk u) he).trans (back _))
  let inc (x : ↥b) : C q n →ₗ[K] P x :=
    Submodule.inclusion (fun z hz => (hp x z).mpr (chart_of_mem _ hz))
  have hm (z : C q n) : matching p F V (fun x => (e x).comp (inc x) z) := by
    intro x y
    apply (agree x y (inc x z) (inc y z)).mpr
    change OnOverlap D q n x.val y.val (z.val - z.val)
    exact ⟨0, by rw [sub_self, mul_zero]; exact (D q _).zero_mem⟩
  obtain ⟨f, hf⟩ := glue_linear p F V hV (fun x => (e x).comp (inc x)) hm
  have ker : (D q n).comap (C q n).subtype = LinearMap.ker f := by
    ext z
    change z.val ∈ D q n ↔ f z = 0
    constructor
    · intro hz
      apply joint_global p F V hV
      intro x
      rw [hf, map_zero]
      exact ((same x (inc x z) 0).mpr
        (by change OnChart D q n x.val (z.val - 0); rw [sub_zero]; exact chart_of_mem _ hz)).trans
        (map_zero (e x))
    · intro hz
      refine sep q n hn _ z.property (fun x hx => ?_)
      let i : ↥b := ⟨x, hx⟩
      have t : e i (inc i z) = e i 0 := by
        change ((e i).comp (inc i)) z = _
        rw [← hf, hz, map_zero, map_zero]
      have r : OnChart D q n x (z.val - 0) := (same i _ _).mp t
      rwa [sub_zero] at r
  have surj : Function.Surjective f := by
    intro s
    choose t ht using fun x => onto x (atOpen (RingHom.id K) p F (V x) s)
    let z : R → R := fun x => if h : x ∈ b then (t ⟨x, h⟩).val else 0
    have ez (x : ↥b) : z x.val = (t x).val := by simp [z, x.property]
    have hz (x : R) (hx : x ∈ b) : OnChart C q n x (z x) := by
      let i : ↥b := ⟨x, hx⟩
      rw [show z x = (t i).val from ez i]
      exact (hp i _).mp (t i).property
    have ho (x : R) (hx : x ∈ b) (y : R) (hy : y ∈ b) : OnOverlap D q n x y (z x - z y) := by
      let i : ↥b := ⟨x, hx⟩
      let j : ↥b := ⟨y, hy⟩
      rw [show z x = (t i).val from ez i, show z y = (t j).val from ez j]
      apply (agree i j (t i) (t j)).mp
      rw [ht, ht]
      exact matching_global p F V s i j
    obtain ⟨w, hw, h⟩ := patch q n hn z hz ho
    refine ⟨⟨w, hw⟩, joint_global p F V hV (fun i => ?_)⟩
    rw [hf]
    refine Eq.trans ((same i (inc i ⟨w, hw⟩) (t i)).mpr ?_) (ht i)
    have r := h i.val i.property
    rw [ez] at r
    exact r
  exact ⟨(Submodule.quotEquivOfEq _ _ ker).trans
    ((f.quotKerEquivOfSurjective surj).trans (overFieldIso p F 0).toLinearEquiv.symm)⟩

end QHD.StacksBridge.Noether
