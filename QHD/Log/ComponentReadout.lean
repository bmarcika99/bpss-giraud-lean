import QHD.Log.PairedResidues
import QHD.Log.TopLayer

/-! # The three linear maps to functions on an affine chart

The dual determinant is regular on the whole open as a section of the
dual line bundle. It inverts the determinant only modulo the component
currently being added. -/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K] [Algebra ℚ K]
    {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {W D : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} {U : AffineFlags A W J}

/-- The two additional properties needed for the reverse
direction. They follow from the same rational descriptions as the flags. -/
structure Complete (U : AffineFlags A W J) : Prop where
  awayO : ∀ x j, ∀ C ∈ U.other j, C.top 0 (U.o x j) ∈ C.R
  extendL : ∀ b : J → H,
    (∀ j i, U.meets j i → (A.branch i).chart.scalar (W i + 0) (b j) ∈ (A.branch i).R) →
    (∀ j, ∀ C ∈ U.other j, C.scalar 0 (b j) ∈ C.R) → ∃ x, U.l x = b

structure BranchFrame (U : AffineFlags A W J) (i : ι) where
  pair : J → ComponentPair H
  regular : ∀ j k, U.meets j k → (pair j).Regular (A.branch k).chart
  away : ∀ j, ∀ C ∈ U.other j, (pair j).Regular C
  adapted : ∀ j, U.meets j i → (pair j).Adapted (A.branch i).chart

private theorem toFunctions {B : ModuleCat.{u} K} {V : Type w} [AddCommGroup V] [Module K V]
    (b : B →ₗ[K] (J → V)) (d : J → (V →ₗ[K] H))
    (near : ∀ x j k, U.meets j k →
      (A.branch k).chart.top (W k + 0) (d j (b x j)) ∈ (A.branch k).R)
    (away : ∀ x j, ∀ C ∈ U.other j, C.top 0 (d j (b x j)) ∈ C.R) :
    ∃ f : B →ₗ[K] U.O.space, ∀ x j, U.o (f x) j = d j (b x j) := by
  have he (x : B) : ∃ y, U.o y = fun j => d j (b x j) :=
    U.extendO _ (near x) (away x)
  choose f hf using he
  refine ⟨{ toFun := f, map_add' := ?_, map_smul' := ?_ },fun x j => congrFun (hf x) j⟩
  · intro x y
    apply U.injO
    funext j
    simp only [hf,map_add,Pi.add_apply]
  · intro c x
    apply U.injO
    change U.o (f (c • x)) = U.o (c • f x)
    funext j
    simp only [hf,map_smul,Pi.smul_apply]

namespace BranchFrame
variable (G : U.BranchFrame i)

structure Readout where
  line : U.L.space →ₗ[K] U.O.space
  left : U.S.space →ₗ[K] U.O.space
  right : U.S.space →ₗ[K] U.O.space
  line_eq : ∀ x j, U.o (line x) j = (G.pair j).q * U.l x j
  left_eq : ∀ y j, U.o (left y) j = (G.pair j).first (U.s y j)
  right_eq : ∀ y j, U.o (right y) j = (G.pair j).second (U.s y j)

theorem readout : Nonempty G.Readout := by
  let l (j : J) : H →ₗ[K] H :=
    ((G.pair j).q • (LinearMap.id : H →ₗ[H] H)).restrictScalars K
  let a (j : J) : (H × H) →ₗ[K] H :=
    ((G.pair j).q • ((G.pair j).n.2 • LinearMap.fst H H H -
      (G.pair j).n.1 • LinearMap.snd H H H)).restrictScalars K
  let b (j : J) : (H × H) →ₗ[K] H :=
    ((G.pair j).q • ((G.pair j).t.1 • LinearMap.snd H H H -
      (G.pair j).t.2 • LinearMap.fst H H H)).restrictScalars K
  have ea (j : J) (y : H × H) : a j y = (G.pair j).first y := by
    change (G.pair j).q * ((G.pair j).n.2*y.1 - (G.pair j).n.1*y.2) = _
    unfold ComponentPair.first wedge
    ring
  obtain ⟨f,hf⟩ := toFunctions (U := U) U.l l
    (fun x j k hk => (G.regular j k hk).low_mem
      ((U.orderL 0 le_rfl _).mp (U.L.start x) j k hk))
    (fun x j C hC => (G.away j C hC).low_mem (U.awayL x j C hC))
  obtain ⟨g,hg⟩ := toFunctions (U := U) U.s a (by
    intro x j k hk
    rw [ea]
    exact (G.regular j k hk).first_mem ((U.orderS 0 le_rfl _).mp (U.S.start x) j k hk))
    (by
      intro x j C hC
      rw [ea]
      exact (G.away j C hC).first_mem (U.awayS x j C hC))
  obtain ⟨p,hp⟩ := toFunctions (U := U) U.s b
    (fun x j k hk => (G.regular j k hk).second_mem
      ((U.orderS 0 le_rfl _).mp (U.S.start x) j k hk))
    (fun x j C hC => (G.away j C hC).second_mem (U.awayS x j C hC))
  exact ⟨⟨f,g,p,hf,fun x j => (hg x j).trans (ea j _),hp⟩⟩

namespace Readout
variable {G} (r : G.Readout)

theorem line_cut (h : 0 ≤ D) {x : U.L.space} (hx : x ∈ U.L.cut D) :
    r.line x ∈ U.O.cut D := by
  apply (U.orderO D h _).mpr
  intro j k hk
  rw [r.line_eq]
  exact (G.regular j k hk).low_mem ((U.orderL D h _).mp hx j k hk)

theorem left_cut (h : 0 ≤ D) {x : U.S.space} (hx : x ∈ U.S.cut D) :
    r.left x ∈ U.O.cut D := by
  apply (U.orderO D h _).mpr
  intro j k hk
  rw [r.left_eq]
  exact (G.regular j k hk).first_mem ((U.orderS D h _).mp hx j k hk)

theorem right_cut (h : 0 ≤ D) {x : U.S.space} (hx : x ∈ U.S.cut D) :
    r.right x ∈ U.O.cut D := by
  apply (U.orderO D h _).mpr
  intro j k hk
  rw [r.right_eq]
  exact (G.regular j k hk).second_mem ((U.orderS D h _).mp hx j k hk)

end Readout
end BranchFrame
end QHD.Log.AffineFlags

#print axioms QHD.Log.AffineFlags.BranchFrame.readout
#print axioms QHD.Log.AffineFlags.BranchFrame.Readout.right_cut
