import QHD.Log.ComponentSymbols

/-! # The difference of restrictions in rational coordinates -/

noncomputable section

namespace QHD.Log
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {F : Type w} [Field F] [Algebra K F] {P : Plane K F}
    {a : RCycle ι} {W D : ICycle ι} {A : Atlas P a}

/-- A restriction to the intersection keeps the rational representative
in the fixed frame. These are restrictions of ordinary sections. -/
structure Face (U : AffineFlags A W Bool) (V : AffineFlags A W Unit) (j : Bool) where
  meets : ∀ i, V.meets () i → U.meets j i
  l : U.L.space →ₗ[K] V.L.space
  s : U.S.space →ₗ[K] V.S.space
  o : U.O.space →ₗ[K] V.O.space
  scalar : ∀ x, V.l (l x) () = U.l x j
  one : ∀ x, V.s (s x) () = U.s x j
  two : ∀ x, V.o (o x) () = U.o x j

namespace Face
variable {U : AffineFlags A W Bool} {V : AffineFlags A W Unit} {j : Bool} (e : Face U V j)

def low : FlagMap U.L V.L where
  map := e.l
  preserves D h x hx := by
    apply (V.orderL D h _).mpr
    rintro ⟨⟩ i hi
    rw [e.scalar]
    exact (U.orderL D h _).mp hx j i (e.meets i hi)

def mid : FlagMap U.S V.S where
  map := e.s
  preserves D h x hx := by
    apply (V.orderS D h _).mpr
    rintro ⟨⟩ i hi
    rw [e.one]
    exact (U.orderS D h _).mp hx j i (e.meets i hi)

def high : FlagMap U.O V.O where
  map := e.o
  preserves D h x hx := by
    apply (V.orderO D h _).mpr
    rintro ⟨⟩ i hi
    rw [e.two]
    exact (U.orderO D h _).mp hx j i (e.meets i hi)

theorem first (d : U.Connection) (t : V.Connection) (x : U.L.space) :
    t.d₀.map (e.l x) = e.s (d.d₀.map x) := by
  apply V.injS
  funext k
  cases k
  rw [t.first,e.scalar,e.one,d.first]

theorem second (d : U.Connection) (t : V.Connection) (x : U.S.space) :
    t.d₁.map (e.s x) = e.o (d.d₁.map x) := by
  apply V.injO
  funext k
  cases k
  rw [t.second,e.one,e.two,d.second]

end Face

structure DoubleCover (A : Atlas P a) (W : ICycle ι) where
  U : AffineFlags A W Bool
  V : AffineFlags A W Unit
  face : ∀ j, Face U V j
  charts : ∀ D i, 0 ≤ D → Nonempty (U.Coordinates D i)
  overlap : ∀ D i, 0 ≤ D → Nonempty (V.Coordinates D i)

namespace DoubleCover
variable (B : DoubleCover A W)

def difference {X Y : CycleFlag ι K} (f g : FlagMap X Y) : FlagMap X Y where
  map := f.map - g.map
  preserves D h x hx := (Y.cut D).sub_mem (f.preserves D h x hx) (g.preserves D h x hx)

def dl := difference (B.face true).low (B.face false).low
def ds := difference (B.face true).mid (B.face false).mid
def do' := difference (B.face true).high (B.face false).high

theorem square₀ (d : B.U.Connection) (t : B.V.Connection) (h : 0 ≤ D) (x : B.U.L.piece D) :
    t.d₀.reduce h (B.dl.reduce h x) = B.ds.reduce h (d.d₀.reduce h x) := by
  obtain ⟨y,rfl⟩ := B.U.L.onto D x
  rw [B.dl.reduce_project,t.d₀.reduce_project,d.d₀.reduce_project,B.ds.reduce_project]
  change B.V.S.project D (t.d₀.map ((B.face true).l y - (B.face false).l y)) =
    B.V.S.project D ((B.face true).s (d.d₀.map y) - (B.face false).s (d.d₀.map y))
  rw [map_sub,(B.face true).first d t,(B.face false).first d t]

theorem square₁ (d : B.U.Connection) (t : B.V.Connection) (h : 0 ≤ D) (x : B.U.S.piece D) :
    t.d₁.reduce h (B.ds.reduce h x) = B.do'.reduce h (d.d₁.reduce h x) := by
  obtain ⟨y,rfl⟩ := B.U.S.onto D x
  rw [B.ds.reduce_project,t.d₁.reduce_project,d.d₁.reduce_project,B.do'.reduce_project]
  change B.V.O.project D (t.d₁.map ((B.face true).s y - (B.face false).s y)) =
    B.V.O.project D ((B.face true).o (d.d₁.map y) - (B.face false).o (d.d₁.map y))
  rw [map_sub,(B.face true).second d t,(B.face false).second d t]

end DoubleCover
end QHD.Log

#print axioms QHD.Log.DoubleCover.square₀
#print axioms QHD.Log.DoubleCover.square₁
