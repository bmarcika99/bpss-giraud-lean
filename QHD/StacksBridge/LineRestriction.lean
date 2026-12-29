import QHD.StacksBridge.LineCoordinates
import QHD.StacksBridge.TangentAction

/-! # Restricting ambient functions to embedded projective lines

Transport the three identifications together. This keeps the two
restriction squares intact when the chart opens are specified by
equalities of inverse images.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.Cohomology.FormalFunctions
open LaurentPolynomial

universe u

namespace QHD.StacksBridge

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

namespace LineCoordinates

structure Pair (K : Type u) [Field K] (U V : (pLine K).Opens) where
  left : Γ(pLine K,U) ≃+* Polynomial K
  right : Γ(pLine K,V) ≃+* Polynomial K
  both : Γ(pLine K,U ⊓ V) ≃+* LaurentPolynomial K
  left_C : ∀ c, left (scalar K U c) = Polynomial.C c
  right_C : ∀ c, right (scalar K V c) = Polynomial.C c
  from_left : ∀ x, both (restrict K (inf_le_left : U ⊓ V ≤ U) x) = (left x).toLaurent
  from_right : ∀ x, both (restrict K (inf_le_right : U ⊓ V ≤ V) x) =
    invert (right x).toLaurent

def standard (K : Type u) [Field K] : Pair K (chart K 0) (chart K 1) where
  left := (poly K 0).symm
  right := (poly K 1).symm
  both := (laurent K).symm
  left_C c := by rw [← poly_C,RingEquiv.symm_apply_apply]
  right_C c := by rw [← poly_C,RingEquiv.symm_apply_apply]
  from_left x := by
    obtain ⟨p,rfl⟩ := (poly K 0).surjective x
    rw [RingEquiv.symm_apply_apply]
    apply (laurent K).injective
    rw [RingEquiv.apply_symm_apply]
    exact (laurent_left K p).symm
  from_right x := by
    obtain ⟨p,rfl⟩ := (poly K 1).surjective x
    rw [RingEquiv.symm_apply_apply]
    apply (laurent K).injective
    rw [RingEquiv.apply_symm_apply]
    exact (laurent_right K p).symm

def of_opens {U V : (pLine K).Opens} (h : U = chart K 0) (k : V = chart K 1) :
    Pair K U V := by
  subst U
  subst V
  exact standard K

end LineCoordinates

namespace EmbeddedLine

variable (Y : EmbeddedLine ρ f) {U V : X.Opens} {R : Type u} [CommRing R]

theorem pull_restrict (h : U ≤ V) (x : Γ(X,V)) :
    Y.j.app U (X.presheaf.map (homOfLE h).op x) =
      LineCoordinates.restrict K (Y.j.preimage_mono h) (Y.j.app V x) :=
  DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
    (Y.j.naturality (homOfLE h).op)) x

theorem pull_scalar (U : X.Opens) (c : K) :
    Y.j.app U (OpenCech.scalars X U (baseRingHom A f (ρ c))) =
      LineCoordinates.scalar K (Y.j ⁻¹ᵁ U) c := by
  refine (Y.pull_restrict (le_top : U ≤ ⊤) (baseRingHom A f (ρ c))).trans ?_
  exact congrArg (LineCoordinates.restrict K (le_top : Y.j ⁻¹ᵁ U ≤ ⊤))
    (RingHom.congr_fun Y.scalars c).symm

/-- Apply the inverse chart isomorphism after restriction along the closed immersion. -/
def readOn (U : X.Opens) (e : Γ(pLine K,Y.j ⁻¹ᵁ U) ≃+* R) : Γ(X,U) →+* R :=
  e.toRingHom.comp (Y.j.app U).hom

theorem readOn_onto (U : X.affineOpens) (e : Γ(pLine K,Y.j ⁻¹ᵁ U.val) ≃+* R) :
    Function.Surjective (Y.readOn U.val e) := by
  letI : IsClosedImmersion Y.j := Y.closed
  intro r
  obtain ⟨s,hs⟩ := e.surjective r
  obtain ⟨t,ht⟩ := Y.j.app_surjective U.val U.property s
  exact ⟨t,(congrArg e ht).trans hs⟩

theorem readOn_kernel {I : X.IdealSheafData} (h : Y.j.ker = I) (U : X.affineOpens)
    (e : Γ(pLine K,Y.j ⁻¹ᵁ U.val) ≃+* R) (t : Γ(X,U.val)) :
    Y.readOn U.val e t = 0 ↔ t ∈ I.ideal U := by
  letI : IsClosedImmersion Y.j := Y.closed
  rw [← h,Y.j.ker_apply,RingHom.mem_ker]
  change e (Y.j.app U.val t) = 0 ↔ Y.j.app U.val t = 0
  exact ⟨fun ht => e.injective (ht.trans (map_zero e).symm),
    fun ht => by rw [ht,map_zero]⟩

def polynomialMap (U : X.Opens) [Algebra K Γ(X,U)] (h : OpenCech.OverBase ρ f U)
    (e : Γ(pLine K,Y.j ⁻¹ᵁ U) ≃+* Polynomial K)
    (hc : ∀ c, e (LineCoordinates.scalar K (Y.j ⁻¹ᵁ U) c) = Polynomial.C c) :
    Γ(X,U) →ₐ[K] Polynomial K where
  toRingHom := Y.readOn U e
  commutes' c := by
    change e (Y.j.app U (algebraMap K Γ(X,U) c)) = Polynomial.C c
    rw [← h c,Y.pull_scalar,hc]

variable (b : LineCoordinates.Pair K (Y.j ⁻¹ᵁ U) (Y.j ⁻¹ᵁ V))

theorem read_left (x : Γ(X,U)) :
    Y.readOn (U ⊓ V) b.both (X.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x) =
      (Y.readOn U b.left x).toLaurent :=
  (congrArg b.both (Y.pull_restrict (inf_le_left : U ⊓ V ≤ U) x)).trans
    (b.from_left (Y.j.app U x))

theorem read_right (x : Γ(X,V)) :
    Y.readOn (U ⊓ V) b.both (X.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op x) =
      invert (Y.readOn V b.right x).toLaurent :=
  (congrArg b.both (Y.pull_restrict (inf_le_right : U ⊓ V ≤ V) x)).trans
    (b.from_right (Y.j.app V x))

end EmbeddedLine
end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.readOn_kernel
#print axioms QHD.StacksBridge.EmbeddedLine.read_left
#print axioms QHD.StacksBridge.EmbeddedLine.read_right
