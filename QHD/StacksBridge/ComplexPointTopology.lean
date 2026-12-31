import QHD.StacksBridge.ComplexPoints
import Mathlib.Topology.Order
import Mathlib.RingTheory.Localization.Away.Basic

/-! # The topology on complex points

Use all local regular functions, with their domains of definition.
On each affine open the topology is already detected by its own ring
of sections. This uses the fraction description on principal opens.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Filter
open scoped Topology

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 260000

variable {X S : Scheme.{0}} (p : X ⟶ S) (b : complexSpec ⟶ S)

def window (U : X.Opens) (s : Γ(X,U)) (D : Set ℂ) : Set (Point p b) :=
  {x | ∃ h : center x ∈ U, value x.hom h s ∈ D}

def tests : Set (Set (Point p b)) :=
  {W | ∃ (U : X.Opens) (s : Γ(X,U)) (D : Set ℂ), IsOpen D ∧ W = window p b U s D}

instance pointTopology : TopologicalSpace (Point p b) := generateFrom (tests p b)

theorem window_open (U : X.Opens) (s : Γ(X,U)) {D : Set ℂ} (hD : IsOpen D) :
    IsOpen (window p b U s D) :=
  isOpen_generateFrom_of_mem (g := tests p b) ⟨U, s, D, hD, rfl⟩

theorem center_preimage_open (U : X.Opens) : IsOpen {x : Point p b | center x ∈ U} := by
  have e : {x : Point p b | center x ∈ U} = window p b U 0 Set.univ :=
    Set.ext fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.choose⟩
  rw [e]
  exact window_open p b U 0 isOpen_univ

theorem center_continuous : Continuous (center : Point p b → X) := by
  apply continuous_def.mpr
  intro D hD
  exact center_preimage_open p b ⟨D, hD⟩

def domain (U : X.Opens) : Opens (Point p b) :=
  ⟨{x | center x ∈ U}, center_preimage_open p b U⟩

def evaluate (U : X.Opens) : Γ(X,U) →+* (domain p b U → ℂ) where
  toFun s x := value x.val.hom (U := U) x.property s
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _

theorem evaluate_continuous (U : X.Opens) (s : Γ(X,U)) :
    Continuous (evaluate p b U s) := by
  apply continuous_def.mpr
  intro D hD
  have e : evaluate p b U s ⁻¹' D =
      (Subtype.val : domain p b U → Point p b) ⁻¹' window p b U s D := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.choose_spec⟩
  rw [e]
  exact (window_open p b U s hD).preimage continuous_subtypeVal

variable {p b} {U V : X.Opens}

/-- Pullback of regular functions tests continuity of a map on points,
even if it changes the base. -/
theorem continuous_postcomp {Y T : Scheme.{0}} {q : Y ⟶ T} {c : complexSpec ⟶ T}
    (f : X ⟶ Y) (F : Point p b → Point q c) (hf : ∀ x, (F x).hom = x.hom ≫ f) :
    Continuous F := by
  apply (continuous_generateFrom_iff (b := tests q c)).mpr
  rintro _ ⟨W, s, D, hD, rfl⟩
  let V := f ⁻¹ᵁ W
  have e : F ⁻¹' window q c W s D = window p b V (f.appLE W V le_rfl s) D := by
    ext x
    change (∃ h : (F x).hom origin ∈ W, value (F x).hom h s ∈ D) ↔ _
    rw [hf]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨h, ?_⟩
      rw [value_comp]
      exact hh
    · rintro ⟨h, hh⟩
      rw [value_comp] at hh
      exact ⟨h, hh⟩
  rw [e]
  exact window_open p b _ _ hD

/-- A single fraction agrees with the given function throughout a
principal neighbourhood, including after any extension to ℂ. -/
theorem local_fraction (hU : IsAffineOpen U) (x : X) (hx : x ∈ U)
    (hy : x ∈ V) (s : Γ(X,V)) :
    ∃ (d a : Γ(X,U)) (n : ℕ) (i : X.basicOpen d ≤ V), x ∈ X.basicOpen d ∧
      ∀ (y : complexSpec ⟶ X) (h : y origin ∈ U) (hd : y origin ∈ X.basicOpen d),
        value y (i hd) s = value y h a / value y h d ^ n := by
  obtain ⟨d, i, hd⟩ := hU.exists_basicOpen_le (⟨x, hy⟩ : V) hx
  letI := hU.isLocalization_basicOpen d
  let t := X.presheaf.map (homOfLE i).op s
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj d t
  refine ⟨d, a, n, i, hd, ?_⟩
  intro y h hy'
  apply (eq_div_iff (pow_ne_zero n ((value_basic y h d).mp hy'))).mpr
  have e := congrArg (fun z => value y hy' z) ha
  change value y hy' (t * (X.presheaf.map (homOfLE (X.basicOpen_le d)).op d) ^ n) =
    value y hy' (X.presheaf.map (homOfLE (X.basicOpen_le d)).op a) at e
  unfold t at e
  rw [map_mul, map_pow, value_res, value_res, value_res] at e
  exact e

theorem continuous_in_affine {Z : Type*} [TopologicalSpace Z] (hU : IsAffineOpen U)
    (F : Z → Point p b) (h : ∀ z, center (F z) ∈ U)
    (hc : ∀ a : Γ(X,U), Continuous fun z => value (F z).hom (h z) a) :
    Continuous F := by
  apply (continuous_generateFrom_iff (b := tests p b)).mpr
  rintro _ ⟨V, s, D, hD, rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hz, hs⟩
  obtain ⟨d, a, n, i, hd, e⟩ := local_fraction hU _ (h z) hz s
  let g := fun t => value (F t).hom (h t) d
  let r := fun t => value (F t).hom (h t) a / g t ^ n
  have hn : g z ≠ 0 := (value_basic _ (h z) d).mp hd
  have hr : ContinuousAt r z :=
    (hc a).continuousAt.div ((hc d).continuousAt.pow n) (pow_ne_zero n hn)
  have hz' : r z ∈ D := by
    change value (F z).hom (h z) a / value (F z).hom (h z) d ^ n ∈ D
    rw [← e _ (h z) hd]
    exact hs
  have hg : ∀ᶠ t in 𝓝 z, g t ≠ 0 := (hc d).continuousAt.eventually_ne hn
  filter_upwards [hg, hr.preimage_mem_nhds (hD.mem_nhds hz')] with t ht ht'
  have hy := (value_basic _ (h t) d).mpr ht
  refine ⟨i hy, ?_⟩
  rw [e _ (h t) hy]
  exact ht'

end QHD.StacksBridge.Analytification
