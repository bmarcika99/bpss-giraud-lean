import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Analysis.Complex.Basic

/-! # Evaluation at complex points

The map from Spec ℂ to the base is fixed. On an affine open the
points above it are exactly the characters extending that map.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace QHD.StacksBridge.Analytification

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 240000

abbrev complexSpec := Spec (CommRingCat.of ℂ)

def origin : complexSpec := default

theorem eq_origin (z : complexSpec) : z = origin := Subsingleton.elim _ _

variable {X S : Scheme.{0}} {U V : X.Opens}

/-- A point of the fibre over the specified complex point of the base. -/
structure Point (p : X ⟶ S) (b : complexSpec ⟶ S) where
  hom : complexSpec ⟶ X
  over : hom ≫ p = b

variable {p : X ⟶ S} {b : complexSpec ⟶ S}

theorem point_ext {x y : Point p b} (e : x.hom = y.hom) : x = y := by
  rcases x with ⟨f, hf⟩
  rcases y with ⟨g, hg⟩
  change f = g at e
  subst g
  rfl

abbrev center (x : Point p b) : X := x.hom origin

theorem over_open (x : complexSpec ⟶ X) (h : x origin ∈ U) : ⊤ ≤ x ⁻¹ᵁ U := by
  intro z _
  rw [eq_origin z]
  exact h

def value (x : complexSpec ⟶ X) (h : x origin ∈ U) : Γ(X,U) →+* ℂ :=
  (x.appLE U ⊤ (over_open x h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom).hom

theorem value_res (x : complexSpec ⟶ X) (h : x origin ∈ V) (i : V ≤ U) (s : Γ(X,U)) :
    value x h (X.presheaf.map (homOfLE i).op s) = value x (i h) s :=
  ConcreteCategory.congr_hom (x.map_appLE_assoc (over_open x h) (homOfLE i).op
    (Scheme.ΓSpecIso (.of ℂ)).hom) s

theorem value_comp {Y : Scheme.{0}} (x : complexSpec ⟶ X) (f : X ⟶ Y)
    {W : Y.Opens} (h : x origin ∈ U) (i : U ≤ f ⁻¹ᵁ W) (s : Γ(Y,W)) :
    value x h (f.appLE W U i s) = value (x ≫ f) (U := W) (i h) s :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE_assoc x f W U ⊤ i
    (over_open x h) (Scheme.ΓSpecIso (.of ℂ)).hom) s

def constants (b : complexSpec ⟶ S) : Γ(S,⊤) →+* ℂ :=
  value b (U := ⊤) trivial

theorem value_base (x : Point p b) (h : center x ∈ U) (s : Γ(S,⊤)) :
    value x.hom h (p.appLE ⊤ U le_top s) = constants b s := by
  exact (value_comp (W := ⊤) x.hom p h
    (by rw [Scheme.Hom.preimage_top]; exact le_top) s).trans
    (congrArg (fun t : complexSpec ⟶ S => constants t s) x.over)

theorem value_basic (x : complexSpec ⟶ X) (h : x origin ∈ U) (s : Γ(X,U)) :
    x origin ∈ X.basicOpen s ↔ value x h s ≠ 0 := by
  have e := Scheme.basicOpen_appLE x ⊤ U (over_open x h) s
  rw [basicOpen_eq_of_affine', inf_eq_right.mpr le_top] at e
  change origin ∈ x ⁻¹ᵁ X.basicOpen s ↔ _
  rw [← e]
  change value x h s ∉ (⊥ : Ideal ℂ) ↔ _
  exact not_congr Ideal.mem_bot

theorem value_recovers (x : complexSpec ⟶ X) (hU : IsAffineOpen U) (h : x origin ∈ U) :
    Spec.map (CommRingCat.ofHom (value x h)) ≫ hU.fromSpec = x := by
  change Spec.map (x.appLE U ⊤ (over_open x h) ≫ (Scheme.ΓSpecIso (.of ℂ)).hom) ≫
    hU.fromSpec = x
  rw [Spec.map_comp, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec x hU
    (isAffineOpen_top complexSpec), IsAffineOpen.fromSpec_top,
    ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

theorem affine_point_ext (hU : IsAffineOpen U) {x y : Point p b}
    (hx : center x ∈ U) (hy : center y ∈ U)
    (e : ∀ s : Γ(X,U), value x.hom hx s = value y.hom hy s) : x = y := by
  apply point_ext
  exact (value_recovers x.hom hU hx).symm.trans
    ((congrArg (fun φ : Γ(X,U) →+* ℂ => Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec)
      (RingHom.ext e : value x.hom hx = value y.hom hy)).trans
        (value_recovers y.hom hU hy))

/-- The character is prescribed on the whole coordinate ring, including
the constants from the base. -/
theorem point_of_character [IsAffine S] (p : X ⟶ S) (b : complexSpec ⟶ S)
    (hU : IsAffineOpen U) (φ : Γ(X,U) →+* ℂ)
    (hb : ∀ a : Γ(S,⊤), φ (p.appLE ⊤ U le_top a) = constants b a) :
    ∃ (x : Point p b) (hx : center x ∈ U), value x.hom hx = φ := by
  let f := Spec.map (CommRingCat.ofHom φ) ≫ hU.fromSpec
  have e : p.appLE ⊤ U le_top ≫ CommRingCat.ofHom φ = CommRingCat.ofHom (constants b) :=
    CommRingCat.hom_ext (RingHom.ext hb)
  have he : f ≫ p = b := by
    unfold f
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top S)
      hU (le_top : U ≤ p ⁻¹ᵁ ⊤), ← Category.assoc, ← Spec.map_comp, e]
    exact value_recovers b (isAffineOpen_top S) trivial
  let x : Point p b := ⟨f, he⟩
  have hx : center x ∈ U := by
    change center x ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact ⟨Spec.map (CommRingCat.ofHom φ) origin, rfl⟩
  refine ⟨x, hx, ?_⟩
  have eq : CommRingCat.ofHom (value x.hom hx) = CommRingCat.ofHom φ := by
    apply Spec.map_injective
    apply (cancel_mono hU.fromSpec).mp
    exact value_recovers x.hom hU hx
  exact congrArg CommRingCat.Hom.hom eq

end QHD.StacksBridge.Analytification
