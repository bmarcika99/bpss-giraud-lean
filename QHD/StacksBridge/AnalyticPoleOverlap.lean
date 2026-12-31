import QHD.StacksBridge.AnalyticPoleControl
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.IntersectionGeneration

/-! # Removing the denominators on a whole affine overlap

Suppose a holomorphic function on U can be extended to T after clearing
powers on each principal open of T contained in U. On U ∩ T it then
belongs to any subring containing regular functions from U and holomorphic
functions from T. Separatedness supplies generation of the overlap ring.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TopologicalSpace
open scoped Topology Manifold ContDiff

namespace QHD.StacksBridge.Analytification

open QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 460000

section Multipliers

variable {A B : Type} [CommRing A] [CommRing B]

def poleMultipliers (ρ : A →+* B) (S : Subring B) (h : ∀ a, ρ a ∈ S) (z : B) : Ideal A where
  carrier := {a | ρ a * z ∈ S}
  zero_mem' := by
    change ρ 0 * z ∈ S
    rw [map_zero, zero_mul]
    exact S.zero_mem
  add_mem' := by
    intro a b ha hb
    change ρ (a + b) * z ∈ S
    rw [map_add, add_mul]
    exact S.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change ρ (a • b) * z ∈ S
    rw [smul_eq_mul, map_mul, mul_assoc]
    exact S.mul_mem (h a) hb

end Multipliers

variable {Y : Scheme.{0}} {V : TopCat.{0}} [ChartedSpace CPlane V]
  (f : holoSpace V ⟶ Y.toRingedSpace) {U T W : Y.Opens}

theorem pole_overlap_regular [Y.IsSeparated] (hU : IsAffineOpen U) (hT : IsAffineOpen T)
    (S : Subring ↥(holoRing (holoOpen f (U ⊓ T))))
    (hu : ∀ a, restrictHolo (holoIncl f (inf_le_left : U ⊓ T ≤ U))
      (holomorphicValue f U a) ∈ S)
    (ht : ∀ b, restrictHolo (holoIncl f (inf_le_right : U ⊓ T ≤ T)) b ∈ S) :
    ∀ a, holomorphicValue f (U ⊓ T) a ∈ S := by
  let i : U ⊓ T ≤ U := inf_le_left
  let j : U ⊓ T ≤ T := inf_le_right
  have he := closure_range_union_range_sectionsRestrict_eq_top U T hU hT rfl i j
  have hc : Subring.closure
      (Set.range (sectionsRestrict i) ∪ Set.range (sectionsRestrict j)) ≤
      S.comap (holomorphicValue f (U ⊓ T)) := by
    apply Subring.closure_le.mpr
    rintro a (⟨b, rfl⟩ | ⟨b, rfl⟩)
    · change holomorphicValue f (U ⊓ T) (Y.presheaf.map (homOfLE i).op b) ∈ S
      rw [holomorphicValue_res]
      exact hu b
    · change holomorphicValue f (U ⊓ T) (Y.presheaf.map (homOfLE j).op b) ∈ S
      rw [holomorphicValue_res]
      exact ht _
  rw [he] at hc
  exact fun a => hc (show a ∈ (⊤ : Subring Γ(Y,U ⊓ T)) from trivial)

/-- The extra factor of d makes the identity valid also at its zeros. -/
theorem clear_across_zero_set (i : W ≤ U) (k : W ≤ T) (d : Γ(Y,T))
    (l : Y.basicOpen d ≤ U)
    (hn : ∀ x : holoOpen f T, (holomorphicValue f T d).val x ≠ 0 →
      x.val ∈ holoOpen f (Y.basicOpen d))
    (z : holoRing (holoOpen f U)) (m : ℕ) (b : holoRing (holoOpen f T))
    (hb : restrictHolo (holoIncl f l) z *
        restrictHolo (holoIncl f (Y.basicOpen_le d)) (holomorphicValue f T d) ^ m =
      restrictHolo (holoIncl f (Y.basicOpen_le d)) b) :
    holomorphicValue f W ((sectionsRestrict k d) ^ (m + 1)) * restrictHolo (holoIncl f i) z =
      restrictHolo (holoIncl f k) (b * holomorphicValue f T d) := by
  rw [map_pow, show holomorphicValue f W (sectionsRestrict k d) =
      restrictHolo (holoIncl f k) (holomorphicValue f T d) from holomorphicValue_res f k d]
  apply Subtype.ext
  funext x
  let u : holoOpen f U := ⟨x.val, holoIncl f i x.property⟩
  let t : holoOpen f T := ⟨x.val, holoIncl f k x.property⟩
  let a := (holomorphicValue f T d).val t
  change a ^ (m + 1) * z.val u = b.val t * a
  by_cases ha : a = 0
  · rw [pow_succ, ha, mul_zero, zero_mul, mul_zero]
  have hx : x.val ∈ holoOpen f (Y.basicOpen d) := hn t ha
  have e : z.val u * a ^ m = b.val t :=
    congrArg (fun w : holoRing (holoOpen f (Y.basicOpen d)) => w.val ⟨x.val, hx⟩) hb
  rw [← e, pow_succ, mul_comm _ (z.val u), mul_assoc]

theorem pole_overlap_mem [Y.IsSeparated] (hU : IsAffineOpen U) (hT : IsAffineOpen T)
    (hn : ∀ (d : Γ(Y,T)) (x : holoOpen f T), (holomorphicValue f T d).val x ≠ 0 →
      x.val ∈ holoOpen f (Y.basicOpen d))
    (z : holoRing (holoOpen f U))
    (hp : ∀ (d : Γ(Y,T)) (j : Y.basicOpen d ≤ U), ∃ (m : ℕ) (b : holoRing (holoOpen f T)),
      restrictHolo (holoIncl f j) z *
        restrictHolo (holoIncl f (Y.basicOpen_le d)) (holomorphicValue f T d) ^ m =
      restrictHolo (holoIncl f (Y.basicOpen_le d)) b)
    (S : Subring ↥(holoRing (holoOpen f (U ⊓ T))))
    (hu : ∀ a, restrictHolo (holoIncl f (inf_le_left : U ⊓ T ≤ U))
      (holomorphicValue f U a) ∈ S)
    (ht : ∀ b, restrictHolo (holoIncl f (inf_le_right : U ⊓ T ≤ T)) b ∈ S) :
    restrictHolo (holoIncl f (inf_le_left : U ⊓ T ≤ U)) z ∈ S := by
  let W := U ⊓ T
  have i : W ≤ U := inf_le_left
  have k : W ≤ T := inf_le_right
  let a := restrictHolo (holoIncl f i) z
  let ρ := holomorphicValue f W
  let I := poleMultipliers ρ S (pole_overlap_regular f hU hT S hu ht) a
  have top : Ideal.span (I : Set Γ(Y,W)) = ⊤ := by
    apply (hU.inf hT).self_le_iSup_basicOpen_iff.mp
    intro y hy
    obtain ⟨d, l, hd⟩ := hT.exists_basicOpen_le (⟨y, i hy⟩ : U) (k hy)
    obtain ⟨m, b, hb⟩ := hp d l
    have hm : (sectionsRestrict k d) ^ (m + 1) ∈ I := by
      change holomorphicValue f W ((sectionsRestrict k d) ^ (m + 1)) *
        restrictHolo (holoIncl f i) z ∈ S
      rw [clear_across_zero_set f i k d l (hn d) z m b hb]
      exact ht _
    refine Opens.mem_iSup.mpr ⟨⟨_, hm⟩, ?_⟩
    change y ∈ Y.basicOpen ((Y.presheaf.map (homOfLE k).op d) ^ (m + 1))
    rw [Y.basicOpen_pow _ (Nat.succ_pos m), Y.basicOpen_res]
    exact ⟨hy, hd⟩
  have one : (1 : Γ(Y,W)) ∈ I := by
    have h : Ideal.span (I : Set Γ(Y,W)) ≤ I := Ideal.span_le.mpr (fun _ hx => hx)
    rw [top] at h
    exact h (show (1 : Γ(Y,W)) ∈ (⊤ : Ideal Γ(Y,W)) from trivial)
  change ρ 1 * a ∈ S at one
  rw [map_one, one_mul] at one
  exact one

end QHD.StacksBridge.Analytification
