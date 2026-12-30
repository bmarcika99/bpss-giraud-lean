import QHD.StacksBridge.PowerModels
import QHD.StacksBridge.SimultaneousGenerators
import QHD.StacksBridge.TwoAffineResolutionCover

/-! # From component generators to a single rational value

Pair the section with a simultaneous generator of its dual. The pairing
is a unit along the closed fibre, hence everywhere by properness. Its
restriction detects the first section at every prime of either chart.
-/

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

open QHD.Log.Pluri QHD.Log.Divisorial

theorem member_of_product (E : ι → X.IdealSheafData) (x : X)
    (hx : x ∈ (∏ i, E i).support) : ∃ i, x ∈ (E i).support := by
  suffices h : ∀ s : Finset ι, x ∈ (∏ i ∈ s, E i).support → ∃ i, x ∈ (E i).support from
    h Finset.univ hx
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty,Scheme.IdealSheafData.one_eq_top,Scheme.IdealSheafData.support_top]
    exact fun h => False.elim h
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Scheme.IdealSheafData.support_mul]
    intro h
    exact Or.elim h (fun u => ⟨i,u⟩) ih

theorem Generates.propagate {s : Γ(F,⊤)} (hs : Generates E s)
    (i : ι) (g : ComponentEquation E i U) (q : Ideal Γ(X,U.val)) (hg : g.x ∈ q)
    (l : Γ(F,U.val) →ₗ[Γ(X,U.val)] Γ(X,U.val)) (hl : l (res F le_top s) ∈ q)
    (v : Γ(F,U.val)) : l v ∈ q := by
  obtain ⟨a,w,e⟩ := hs U i g v
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact q.add_mem (q.mul_mem_left a hl) (Ideal.mul_mem_right _ _ hg)

variable [IsIntegral X] [Algebra K X.functionField]

theorem pair_nonvanishing [F.IsQuasicoherent] [(structureModule X).IsQuasicoherent]
    (a : InvertibleLine F) (e : Reduced.tensor J F ≅ structureModule X)
    {s : Γ(F,⊤)} {t : Γ(J,⊤)} (hs : Generates E s) (ht : Generates E t)
    (h : Coefficients ρ f) (B : Model E V F)
    (reg : ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, HasValue h B P x z)
    (P : Piece E V) (x : P.face.val) (i : ι) (hi : x.val ∈ (E i).support) :
    x.val ∈ X.basicOpen (LinePairing.pair a e ⊤ t s : Γ(X,⊤)) := by
  let q := (P.face.property.primeIdealOf x).asIdeal
  have hg : (P.eqn i).x ∈ q :=
    (support_iff (E i) P.face x).mp hi (((P.eqn i).ideal _).mpr (dvd_refl _))
  let p : Γ(J,P.face.val) →ₗ[Γ(X,P.face.val)]
      (Γ(F,P.face.val) →ₗ[Γ(X,P.face.val)] Γ(X,P.face.val)) :=
    LinePairing.pair a e P.face.val
  have ne : p (res J le_top t) (res F le_top s) ∉ q := by
    intro hp
    obtain ⟨_,u,l,hl,_⟩ := reg P x
    obtain ⟨v,hv⟩ := (LinePairing.affine a e P.face.property).surjective l
    change p v = l at hv
    have hu := hs.propagate i (P.eqn i) q hg (p (res J le_top t)) hp u
    have H : p v u ∈ q := ht.propagate i (P.eqn i) q hg (p.flip u) hu v
    rw [hv] at H
    exact hl H
  have mem := (P.face.property.mem_basicOpen_iff_notMem_primeIdealOf x _).mpr ne
  change x.val ∈ X.basicOpen (LinePairing.pair a e P.face.val
    (res J le_top t) (res F le_top s) : Γ(X,P.face.val)) at mem
  rw [LinePairing.pair_res] at mem
  change x.val ∈ X.basicOpen (X.presheaf.map (homOfLE (show P.face.val ≤ ⊤ from le_top)).op
    (LinePairing.pair a e ⊤ t s)) at mem
  rw [X.basicOpen_res] at mem
  exact mem.2

variable [IsProper f] [IsLocallyNoetherian X] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V} [IsLocalRing A] [IsNoetherianRing A]

theorem global_generator_of_enoughScalars
    (hK : QHD.GoodCharacteristic.EnoughScalars K (Fintype.card ι))
    (snc : D.transverse) (r : ExceptionalFamily f E)
    (hr : M.RationalNumerical) (a : InvertibleLine F) (hd : ZeroDegree Y a)
    (h : Coefficients ρ f) (B : Model E V F)
    (reg : ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, HasValue h B P x z) :
    ∃ s : Γ(F,⊤), ∀ P : Piece E V, ∀ x : P.face.val, ∀ z, HasValue h B P x z →
      SameOrder (ring h x.val) ((B.v P).val (res F le_top s)) z := by
  obtain ⟨J,j,hj,⟨e⟩⟩ := dual_exists a
  have dj : ZeroDegree Y j := by
    intro i
    rw [hj,map_neg,hd i,neg_zero]
  letI : F.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ F a
  letI : J.IsCoherent :=
    @Stacks.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _ J j
  letI := qc a
  letI := qc (unit_inv X)
  have o := twists snc (unit_inv X) (unit_degree Y)
  obtain ⟨s,hs⟩ := exists_generator_of_enoughScalars hK r hr o (twists snc a hd)
  obtain ⟨t,ht⟩ := exists_generator_of_enoughScalars hK r hr o (twists snc j dj)
  let c : Γ(X,⊤) := LinePairing.pair a e ⊤ t s
  have top : X.basicOpen c = ⊤ := by
    apply eq_top_of_contains_closed_fibre f
    intro z
    let y := f.fiberι (IsLocalRing.closedPoint A) z
    have hy : y ∈ ((∏ i, E i).support : Set X) := by
      rw [r.support]
      change y ∈ f ⁻¹' {IsLocalRing.closedPoint A}
      have hy' : y ∈ Set.range (f.fiberι (IsLocalRing.closedPoint A)) := ⟨z,rfl⟩
      exact (f.range_fiberι (IsLocalRing.closedPoint A)) ▸ hy'
    obtain ⟨i,hi⟩ := member_of_product E y hy
    rcases covers_point V y with hu|hv
    · exact pair_nonvanishing a e hs ht h B reg (Piece.first D i) ⟨y,hu⟩ i hi
    · exact pair_nonvanishing a e hs ht h B reg (Piece.second D i) ⟨y,hv⟩ i hi
  refine ⟨s,?_⟩
  intro P x z hz
  letI := P.ne
  apply (B.v P).generator (generic_fraction P.face.property) (atPoint h P.face.property x)
    hz _ (LinePairing.pair a e P.face.val (res J le_top t))
  have mem : x.val ∈ X.basicOpen (LinePairing.pair a e P.face.val
      (res J le_top t) (res F le_top s) : Γ(X,P.face.val)) := by
    rw [LinePairing.pair_res]
    change x.val ∈ X.basicOpen (X.presheaf.map (homOfLE (show P.face.val ≤ ⊤ from le_top)).op c)
    rw [X.basicOpen_res,top]
    exact ⟨x.property,trivial⟩
  exact (P.face.property.mem_basicOpen_iff_notMem_primeIdealOf x _).mp mem

theorem global_generator [Infinite K] (snc : D.transverse) (r : ExceptionalFamily f E)
    (hr : M.RationalNumerical) (a : InvertibleLine F) (hd : ZeroDegree Y a)
    (h : Coefficients ρ f) (B : Model E V F)
    (reg : ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, HasValue h B P x z) :
    ∃ s : Γ(F,⊤), ∀ P : Piece E V, ∀ x : P.face.val, ∀ z, HasValue h B P x z →
      SameOrder (ring h x.val) ((B.v P).val (res F le_top s)) z :=
  global_generator_of_enoughScalars (QHD.GoodCharacteristic.enoughScalars_of_infinite _)
    snc r hr a hd h B reg

end QHD.StacksBridge.OpenCech.Pluri
