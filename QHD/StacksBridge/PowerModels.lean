import QHD.Log.BivectorValues
import QHD.StacksBridge.PowerTwist

/-! # Rational values on the two charts and their intersection

Every construction commutes with restriction, even when the equations
on the smaller affine are chosen independently.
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

structure Piece (E : ι → X.IdealSheafData) (V : Cover X) where
  face : X.affineOpens
  ne : Nonempty face.val
  le : V.over ≤ face.val
  eqn : ∀ i, ComponentEquation E i face

namespace Piece
variable (D : TangentCharts Y E M V)

def first [IsProper f] (i : ι) : Piece E V :=
  ⟨firstOpen V,⟨⟨center D i,(first_centers D).mem i⟩⟩,V.l,D.onU⟩

def second [IsProper f] (i : ι) : Piece E V :=
  ⟨secondOpen V,⟨⟨center D i,(second_centers D).mem i⟩⟩,V.r,D.onV⟩

def both [IsProper f] (i : ι) : Piece E V :=
  ⟨commonOpen f V,⟨centerPoint D i⟩,le_rfl,fun k =>
    (D.onU k).restrictTo (V := commonOpen f V) V.l⟩

abbrev j [IsIntegral X] (P : Piece E V) : Γ(X,P.face.val) →+* X.functionField :=
  letI := P.ne
  generic X P.face.val

end Piece

variable [IsIntegral X]

structure Model (E : ι → X.IdealSheafData) (V : Cover X) (F : X.Modules) where
  v : ∀ P : Piece E V, Value P.j Γ(F,P.face.val)
  natural : ∀ (P Q : Piece E V) (l : Q.face.val ≤ P.face.val) (s : Γ(F,P.face.val)),
    (v Q).val (res F l s) = (v P).val s

variable [Algebra K X.functionField] {h : Coefficients ρ f}

def HasValue (h : Coefficients ρ f) (A : Model E V F)
    (P : Piece E V) (x : P.face.val) (z : X.functionField) : Prop :=
  (A.v P).Local (P.face.property.primeIdealOf x).asIdeal (ring h x.val) z

theorem HasValue.adjust {A : Model E V F} {P : Piece E V} {x : P.face.val}
    {a b : X.functionField} (ha : HasValue h A P x a)
    (e : SameOrder (ring h x.val) a b) : HasValue h A P x b := by
  obtain ⟨t,m,hm,ht⟩ := ha
  exact ⟨t,m,hm,ht.trans e⟩

def scalarModel (E : ι → X.IdealSheafData) (V : Cover X) : Model E V (structureModule X) where
  v P :=
    letI := P.ne
    ⟨P.j.toAddMonoidHom,fun a b => map_mul P.j a b,generic_injective P.face.val⟩
  natural P Q l s := by
    letI := P.ne
    letI := Q.ne
    exact generic_res l s

theorem scalar_value (h : Coefficients ρ f) (P : Piece E V) (x : P.face.val) :
    HasValue h (scalarModel E V) P x 1 := by
  refine ⟨(1 : Γ(X,P.face.val)),LinearMap.id,
    (P.face.property.primeIdealOf x).isPrime.one_notMem,?_⟩
  change SameOrder (ring h x.val) (P.j 1) 1
  rw [map_one]
  exact SameOrder.refl _ one_ne_zero

def idealModel (E : ι → X.IdealSheafData) (V : Cover X) (T : ICycle ι) :
    Model E V (twisted E (structureModule X) T) where
  v P := by
    letI := P.ne
    let m : Γ(twisted E (structureModule X) T,P.face.val) →ₗ[Γ(X,P.face.val)] Γ(X,P.face.val) :=
      ExactSections.onRing (cycleTwistι (integralCycleIdeal E T) (structureModule X)) P.face.val
    exact ⟨P.j.toAddMonoidHom.comp m.toAddMonoidHom,
      fun a b => by
        change P.j (m (a • b)) = P.j a * P.j (m b)
        rw [map_smul]
        exact map_mul P.j a (m b),
      (generic_injective P.face.val).comp
        (inj_app (cycleTwistι (integralCycleIdeal E T) (structureModule X)) P.face.val)⟩
  natural P Q l s := by
    letI := P.ne
    letI := Q.ne
    let m := cycleTwistι (integralCycleIdeal E T) (structureModule X)
    change Q.j (m.app Q.face.val (res (twisted E (structureModule X) T) l s)) =
      P.j (m.app P.face.val s)
    rw [app_res]
    exact generic_res l (m.app _ s)

theorem ideal_value [IsProper f] [(structureModule X).IsCoherent]
    {D : TangentCharts Y E M V} (snc : D.transverse) (h : Coefficients ρ f)
    (T : ICycle ι) (ht : 0 ≤ T) (P : Piece E V) (x : P.face.val) :
    HasValue h (idealModel E V T) P x (P.j (generator P.eqn T)) := by
  letI := P.ne
  letI : (structureModule X).IsQuasicoherent := _root_.isQuasicoherent_of_isCoherent _
  have nz := generator_ne snc P.le P.eqn T
  obtain ⟨d,hd⟩ := scalar_divide (integralCycleIdeal E T) P.face _
    nz (principal P.eqn T ht)
  refine ⟨d.symm 1,d.toLinearMap,?_,?_⟩
  · change d (d.symm 1) ∉ (P.face.property.primeIdealOf x).asIdeal
    rw [d.apply_symm_apply]
    exact (P.face.property.primeIdealOf x).isPrime.one_notMem
  · change SameOrder _ (P.j ((cycleTwistι (integralCycleIdeal E T) (structureModule X)).app P.face.val (d.symm 1))) _
    rw [hd,d.apply_symm_apply,mul_one]
    exact SameOrder.refl _ (fun e => nz (generic_injective P.face.val (e.trans (map_zero P.j).symm)))

variable [IsLocallyNoetherian X]

theorem quotient_model (h : Coefficients ρ f) (a : InvertibleLine F) (b : InvertibleLine G)
    (ev : Reduced.tensor L F ≅ G) (A : Model E V F) (B : Model E V G)
    (reg : ∀ P : Piece E V, ∀ x : P.face.val, ∃ z, HasValue h A P x z) :
    ∃ C : Model E V L, ∀ P : Piece E V, ∀ x : P.face.val, ∀ y z,
      HasValue h A P x y → HasValue h B P x z → HasValue h C P x (z / y) := by
  letI := qc a
  letI := qc b
  have nz (P : Piece E V) : ∃ t, (A.v P).val t ≠ 0 := by
    obtain ⟨z,hz⟩ := reg P (Classical.choice P.ne)
    obtain ⟨u,_,_,e⟩ := hz
    exact ⟨u,e.left⟩
  have aux (P : Piece E V) :
      ∃ c : Value P.j Γ(L,P.face.val), ∀ s t,
        (B.v P).val (LinePairing.affine a ev P.face.property s t) = c.val s * (A.v P).val t := by
    letI := P.ne
    exact (A.v P).quotient (B.v P) (generic_fraction P.face.property)
      (LinePairing.affine a ev P.face.property) (nz P)
  choose c eq using aux
  have comp (P Q : Piece E V) (l : Q.face.val ≤ P.face.val) (s : Γ(L,P.face.val)) :
      (c Q).val (res L l s) = (c P).val s := by
    obtain ⟨t,nt⟩ := nz P
    apply mul_right_cancel₀ nt
    rw [← A.natural P Q l t,← eq, A.natural,← eq]
    change (B.v Q).val (LinePairing.pair a ev Q.face.val (res L l s) (res F l t)) =
      (B.v P).val (LinePairing.pair a ev P.face.val s t)
    rw [LinePairing.pair_res,B.natural]
  refine ⟨⟨c,comp⟩,?_⟩
  intro P x y z hy hz
  letI := P.ne
  exact (A.v P).quotient_local (B.v P) (C := c P) (atPoint h P.face.property x)
    (LinePairing.affine a ev P.face.property) (eq P) hy hz

end QHD.StacksBridge.OpenCech.Pluri
