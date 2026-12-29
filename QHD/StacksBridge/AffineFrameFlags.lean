import QHD.StacksBridge.RationalEquivalence

/-! # The three flags in one Čech degree

All the spaces below are actual section spaces or their binary products.
The intermediate representation records the same argument once for each
of the three matrices. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L F : X.Modules} {W D : ICycle ι}
    [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    {V : Type w} [AddCommGroup V] [Module H V] [Module K V] {r : Rows P V}
    {J : Type} {B : J → Places atlas}

structure Representation (B : J → Places atlas) (W : ICycle ι) (r : Rows P V) where
  flag : CycleFlag ι K
  rep : flag.space →ₗ[K] (J → V)
  inj : Function.Injective rep
  image : ∀ y : J → V, (∃ x, rep x = y) ↔ ∀ j, (B j).fits r W (y j)
  order : ∀ D, 0 ≤ D → ∀ x, x ∈ flag.cut D ↔
    ∀ j i, (B j).meets i → Rows.test r (atlas.branch i).chart (W i + D i) (rep x j)

namespace Representation

def single [F.IsCoherent] {T : AffineRingData E atlas U}
    (c : AffineFrame ρ f T F r) (hW : 0 ≤ W) :
    Representation (fun _ : Unit => T.places) W r where
  flag := twistFlag ρ f E F W U.val
  rep := LinearMap.pi fun _ => c.rep W
  inj := fun _ _ h => c.inj W (congrFun h ())
  image y := by
    constructor
    · rintro ⟨x,rfl⟩ _
      exact (c.range_iff hW _).mp ⟨x,rfl⟩
    · intro h
      obtain ⟨x,hx⟩ := (c.range_iff hW _).mpr (h ())
      exact ⟨x,by funext j; cases j; exact hx⟩
  order D hD x := by
    exact (c.order_iff hW hD x).trans ⟨fun h _ => h,fun h => h ()⟩

private def productMap {M N : Type u} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (g : M →ₗ[K] (Unit → V)) (h : N →ₗ[K] (Unit → V)) :
    (M × N) →ₗ[K] (Bool → V) where
  toFun x b := if b then g x.1 () else h x.2 ()
  map_add' x y := by
    funext b
    cases b
    · exact congrFun (map_add h x.2 y.2) ()
    · exact congrFun (map_add g x.1 y.1) ()
  map_smul' k x := by
    funext b
    cases b
    · exact congrFun (map_smul h k x.2) ()
    · exact congrFun (map_smul g k x.1) ()

def pair {T T' : Places atlas}
    (c : Representation (fun _ : Unit => T) W r)
    (d : Representation (fun _ : Unit => T') W r) :
    Representation (fun b : Bool => if b then T else T') W r where
  flag := pairFlag c.flag d.flag
  rep := productMap c.rep d.rep
  inj := by
    intro x y h
    apply Prod.ext
    · apply c.inj
      funext j
      cases j
      exact congrFun h true
    · apply d.inj
      funext j
      cases j
      exact congrFun h false
  image y := by
    constructor
    · rintro ⟨x,rfl⟩ b
      cases b
      · exact (d.image (d.rep x.2)).mp ⟨x.2,rfl⟩ ()
      · exact (c.image (c.rep x.1)).mp ⟨x.1,rfl⟩ ()
    · intro h
      obtain ⟨x,hx⟩ := (c.image (fun _ => y true)).mpr (fun _ => h true)
      obtain ⟨z,hz⟩ := (d.image (fun _ => y false)).mpr (fun _ => h false)
      refine ⟨(x,z),?_⟩
      funext b
      cases b
      · exact congrFun hz ()
      · exact congrFun hx ()
  order D hD x := by
    change (x.1 ∈ c.flag.cut D ∧ x.2 ∈ d.flag.cut D) ↔ _
    constructor
    · rintro ⟨hx,hz⟩ b
      cases b
      · exact (d.order D hD _).mp hz ()
      · exact (c.order D hD _).mp hx ()
    · intro h
      exact ⟨(c.order D hD _).mpr (fun _ => h true),
        (d.order D hD _).mpr (fun _ => h false)⟩

theorem away (c : Representation B W r) (x : c.flag.space) (j : J) :
    ∀ C ∈ (B j).other, Rows.test r C 0 (c.rep x j) :=
  (((B j).fits_iff r W _).mp ((c.image _).mp ⟨x,rfl⟩ j)).2

theorem extend (c : Representation B W r) (y : J → V)
    (h : ∀ j i, (B j).meets i → Rows.test r (atlas.branch i).chart (W i + 0) (y j))
    (g : ∀ j, ∀ C ∈ (B j).other, Rows.test r C 0 (y j)) :
    ∃ x, c.rep x = y := by
  apply (c.image _).mpr
  intro j
  apply ((B j).fits_iff _ _ _).mpr
  exact ⟨fun i hi => by simpa only [add_zero] using h j i hi,g j⟩

def flags (l : Representation B W (Rows.line P)) (s : Representation B W (Rows.fields P))
    (o : Representation B W (Rows.volume P)) : AffineFlags atlas W J where
  meets j := (B j).meets
  other j := (B j).other
  L := l.flag
  S := s.flag
  O := o.flag
  l := l.rep
  s := s.rep
  o := o.rep
  injL := l.inj
  injS := s.inj
  injO := o.inj
  orderL D h x := by simpa only [Rows.line_test, Transverse.chart] using l.order D h x
  orderS D h x := by simpa only [Rows.fields_test] using s.order D h x
  orderO D h x := by simpa only [Rows.volume_test, Transverse.chart] using o.order D h x
  awayL x j C h := (Rows.line_test _ _ _).mp (l.away x j C h)
  awayS x j C h := (Rows.fields_test _ _ _).mp (s.away x j C h)
  extendS y h g := s.extend y (fun j i hi => (Rows.fields_test _ _ _).mpr (h j i hi))
    (fun j C hC => (Rows.fields_test _ _ _).mpr (g j C hC))
  extendO y h g := o.extend y (fun j i hi => (Rows.volume_test _ _ _).mpr (h j i hi))
    (fun j C hC => (Rows.volume_test _ _ _).mpr (g j C hC))

end Representation
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Representation.single
#print axioms QHD.StacksBridge.OpenCech.Representation.pair
#print axioms QHD.StacksBridge.OpenCech.Representation.flags
