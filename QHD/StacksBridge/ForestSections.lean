import QHD.StacksBridge.AffineForest
import QHD.StacksBridge.SectionsAtZero

/-! # Normalization of H⁰ on a reduced exceptional forest

The matching condition is intrinsic to the two affine restrictions. It
requires no choice of fibre bases. The map out of H⁰ is the restriction
induced by the component quotient morphism on X. -/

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
    {i : ι} {t : ComponentSequences E O S L}

open QHD.Algebra

namespace Forest

variable {M : Intersection ι}

abbrev read (ρ : K →+* A) (f : X ⟶ Spec (.of A)) (E : ι → X.IdealSheafData)
    (F : X.Modules) [F.IsCoherent] (W : ICycle ι) (d : ReducedBlock D) (i : Piece D) :=
  fieldMap ρ f 0 (toPiece E F W d.effective i.property)

theorem read_restriction [F.IsCoherent] (d : ReducedBlock D) (i : Piece D)
    (x : fieldH ρ f 0 (twisted E F W)) :
    read ρ f E F W d i (restriction ρ f E F W D x) =
      restriction ρ f E F W (basisCycle i.val) x :=
  fieldMap_composite ρ f 0 (factor_eq E F W d.effective i.property) x

theorem read_open [F.IsCoherent] (d : ReducedBlock D) (i : Piece D) (V : X.Opens)
    (x : fieldH ρ f 0 (onCycle E F W D)) :
    atOpen ρ f _ V (read ρ f E F W d i x) =
      (toPiece E F W d.effective i.property).app V (atOpen ρ f _ V x) :=
  atOpen_map ρ f V (toPiece E F W d.effective i.property) x

/-- Agreement at the crossing, tested on both members of the cover. -/
def Match (C : Cover X) (ρ : K →+* A) (f : X ⟶ Spec (.of A))
    (E : ι → X.IdealSheafData) (F : X.Modules) (W : ICycle ι) (i j : ι)
    (x : fieldH ρ f 0 (onComponent E F W i))
    (y : fieldH ρ f 0 (onComponent E F W j)) : Prop :=
  PairLift E F W ⟨C.U,C.affineU⟩ i j (atOpen ρ f _ C.U x) (atOpen ρ f _ C.U y) ∧
  PairLift E F W ⟨C.V,C.affineV⟩ i j (atOpen ρ f _ C.V x) (atOpen ρ f _ C.V y)

theorem match_read [F.IsCoherent] (C : Cover X) (d : ReducedBlock D)
    (x : fieldH ρ f 0 (onCycle E F W D)) (i j : Piece D) :
    Match C ρ f E F W i.val j.val (read ρ f E F W d i x) (read ρ f E F W d j x) := by
  unfold Match
  simp only [read_open]
  exact ⟨affine_pair (U := ⟨C.U,C.affineU⟩) d (atOpen ρ f _ C.U x) i j,
    affine_pair (U := ⟨C.V,C.affineV⟩) d (atOpen ρ f _ C.V x) i j⟩

variable [F.IsCoherent]

theorem detect (C : Cover X)
    {B : AffineRingData E atlas ⟨C.U,C.affineU⟩}
    {B' : AffineRingData E atlas ⟨C.V,C.affineV⟩}
    (l : AffineFrame ρ f B F r) (q : AffineFrame ρ f B' F r)
    (hW : 0 ≤ W) (d : ReducedBlock D)
    (x y : fieldH ρ f 0 (onCycle E F W D))
    (h : ∀ i, read ρ f E F W d i x = read ρ f E F W d i y) : x = y := by
  have eq (V : X.Opens) (i : Piece D) :
      (toPiece E F W d.effective i.property).app V (atOpen ρ f _ V x) =
        (toPiece E F W d.effective i.property).app V (atOpen ρ f _ V y) := by
    rw [← read_open d i,← read_open d i,h]
  apply C.joint
  · exact affine_detect l hW d (atOpen ρ f _ C.U x) (atOpen ρ f _ C.U y) (eq C.U)
  · exact affine_detect q hW d (atOpen ρ f _ C.V x) (atOpen ρ f _ C.V y) (eq C.V)

theorem glue_tuple (C : Cover X) {ho : IsAffineOpen C.over}
    {B : AffineRingData E atlas ⟨C.over,ho⟩} (b : AffineFrame ρ f B F r)
    (hW : 0 ≤ W) (d : ReducedBlock D) (forest : LeafPeelable M.Adjacent)
    (disj : DisjointOffEdges E M)
    (y : ∀ i : Piece D, fieldH ρ f 0 (onComponent E F W i.val))
    (h : ∀ i j : Piece D, M.Adjacent i.val j.val →
      Match C ρ f E F W i.val j.val (y i) (y j)) :
    ∃ x : fieldH ρ f 0 (onCycle E F W D), ∀ i, read ρ f E F W d i x = y i := by
  let T := onCycle E F W D
  obtain ⟨u,hu⟩ := affine_glue (F := F) (W := W) d forest
    (disj.separated ⟨C.U,C.affineU⟩) (fun i => atOpen ρ f _ C.U (y i))
    (fun i j e => (h i j e).1)
  obtain ⟨v,hv⟩ := affine_glue (F := F) (W := W) d forest
    (disj.separated ⟨C.V,C.affineV⟩) (fun i => atOpen ρ f _ C.V (y i))
    (fun i j e => (h i j e).2)
  have he : restrict ρ f T C.l u = restrict ρ f T C.r v := by
    apply affine_detect b hW d
    intro i
    let a := toPiece E F W d.effective i.property
    change a.app C.over (res T C.l u) = a.app C.over (res T C.r v)
    rw [app_res,app_res]
    have eu : a.app C.U u = atOpen ρ f _ C.U (y i) := hu i
    have ev' : a.app C.V v = atOpen ρ f _ C.V (y i) := hv i
    rw [eu,ev']
    exact (atOpen_res ρ f _ C.l (y i)).trans (atOpen_res ρ f _ C.r (y i)).symm
  obtain ⟨x,hx,hx'⟩ := C.descend (ρ := ρ) (f := f) (F := T) u v he
  refine ⟨x,?_⟩
  intro i
  apply C.joint
  · rw [read_open,hx]
    exact hu i
  · rw [read_open,hx']
    exact hv i

end Forest

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.Forest.read_restriction
#print axioms QHD.StacksBridge.OpenCech.Forest.match_read
#print axioms QHD.StacksBridge.OpenCech.Forest.detect
#print axioms QHD.StacksBridge.OpenCech.Forest.glue_tuple
