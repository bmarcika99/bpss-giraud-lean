import QHD.Log.AffineFlags

/-! # The two symbols on an affine component

Use separate trivializations of L and O on the affine part of Eᵢ.
For S the left coordinate is the quotient onto L. The right coordinate
is prescribed only on the normal subspace, where it is intrinsic.
In particular no global splitting of S on the projective curve is used.
-/

noncomputable section

namespace QHD.Log.AffineFlags
open QHD.Numerical QHD.Numerical.Intersection QHD.Geometry

universe u v w
variable {ι : Type v} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {F : Type w} [Field F] [Algebra K F] {P : Plane K F}
    {a : RCycle ι} {W D : ICycle ι} {J : Type} {i : ι}
    {A : Atlas P a} (U : AffineFlags A W J)

/-- The three restriction maps are recorded on cut D, with arbitrary
linear extensions to the ambient sections. The two representatives
give the generic coefficients in the chosen frames modulo x. -/
structure Coordinates (D : ICycle ι) (i : ι) where
  V : ModuleCat.{u} K
  l : U.L.space →ₗ[K] V
  s : U.S.space →ₗ[K] (V × V)
  o : U.O.space →ₗ[K] V
  ontoL : ∀ v, ∃ x ∈ U.L.cut D, l x = v
  ontoS : ∀ v, ∃ x ∈ U.S.cut D, s x = v
  ontoO : ∀ v, ∃ x ∈ U.O.cut D, o x = v
  low : V →ₗ[K] (J → F)
  high : V →ₗ[K] (J → F)
  scalar : ∀ x ∈ U.L.cut D, ∀ v, l x = v ↔ ∀ j, U.meets j i →
    (A.branch i).chart.vanishes
      ((A.branch i).chart.scalar (W i + D i) (U.l x j) - low v j)
  left : ∀ x ∈ U.S.cut D, ∀ v, (s x).1 = v ↔ ∀ j, U.meets j i →
    (A.branch i).chart.vanishes
      ((A.branch i).chart.left (W i + D i) (U.s x j) - low v j)
  right : ∀ x ∈ U.S.cut D, (s x).1 = 0 → ∀ v, (s x).2 = v ↔ ∀ j, U.meets j i →
    (A.branch i).chart.vanishes
      ((A.branch i).chart.right (W i + D i) (U.s x j) - high v j)
  top : ∀ x ∈ U.O.cut D, ∀ v, o x = v ↔ ∀ j, U.meets j i →
    (A.branch i).chart.vanishes
      ((A.branch i).chart.top (W i + D i) (U.o x j) - high v j)

private theorem next_order (test : J → ι → ℤ → Prop) (h : ICycle ι → Prop)
    (e : ∀ B, 0 ≤ B → (h B ↔ ∀ j t, U.meets j t → test j t (W t + B t)))
    (hD : 0 ≤ D) (hx : h D) (i : ι) :
    h (bump D i) ↔ ∀ j, U.meets j i → test j i (W i + D i + 1) := by
  rw [e _ (hD.trans (le_bump D i))]
  constructor
  · intro hn j hj
    simpa only [bump_same,add_assoc] using hn j i hj
  · intro hn j t ht
    by_cases he : t = i
    · subst t
      simpa only [bump_same,add_assoc] using hn j ht
    · rw [bump_other _ he]
      exact (e D hD).mp hx j t ht

namespace Coordinates
variable {U}

theorem detectL (G : U.Coordinates D i) (h : 0 ≤ D) (x : U.L.space) (hx : x ∈ U.L.cut D) :
    x ∈ U.L.cut (bump D i) ↔ G.l x = 0 := by
  rw [next_order U (fun j t k => (A.branch t).chart.scalar k (U.l x j) ∈ (A.branch t).R)
    (fun B => x ∈ U.L.cut B) (fun B hB => U.orderL B hB x) h hx i,G.scalar x hx 0]
  simp only [map_zero,Pi.zero_apply,sub_zero]
  constructor
  · intro hn j hj
    exact ((A.branch i).chart.scalar_step (W i + D i) (U.l x j)).mp (hn j hj)
  · intro hn j hj
    exact ((A.branch i).chart.scalar_step (W i + D i) (U.l x j)).mpr (hn j hj)

theorem detectO (G : U.Coordinates D i) (h : 0 ≤ D) (x : U.O.space) (hx : x ∈ U.O.cut D) :
    x ∈ U.O.cut (bump D i) ↔ G.o x = 0 := by
  rw [next_order U (fun j t k => (A.branch t).chart.top k (U.o x j) ∈ (A.branch t).R)
    (fun B => x ∈ U.O.cut B) (fun B hB => U.orderO B hB x) h hx i,G.top x hx 0]
  simp only [map_zero,Pi.zero_apply,sub_zero]
  constructor
  · intro hn j hj
    exact ((A.branch i).chart.top_step (W i + D i) (U.o x j)).mp (hn j hj)
  · intro hn j hj
    exact ((A.branch i).chart.top_step (W i + D i) (U.o x j)).mpr (hn j hj)

theorem detectS (G : U.Coordinates D i) (h : 0 ≤ D) (x : U.S.space) (hx : x ∈ U.S.cut D) :
    x ∈ U.S.cut (bump D i) ↔ G.s x = 0 := by
  rw [next_order U (fun j t k => (A.branch t).chart.regular k (U.s x j))
    (fun B => x ∈ U.S.cut B) (fun B hB => U.orderS B hB x) h hx i]
  have hl := G.left x hx 0
  have hr := fun h₀ : (G.s x).1 = 0 => G.right x hx h₀ 0
  simp only [map_zero,Pi.zero_apply,sub_zero] at hl hr
  simp only [Chart.regular_step]
  constructor
  · intro hn
    have hz := hl.mpr (fun j hj => (hn j hj).1)
    exact Prod.ext hz ((hr hz).mpr (fun j hj => (hn j hj).2))
  · intro hz j hj
    have he : (G.s x).1 = 0 := congrArg Prod.fst hz
    exact ⟨hl.mp he j hj,(hr he).mp (congrArg Prod.snd hz) j hj⟩

theorem weight_shift [Algebra ℚ K] (A : Atlas P a) (W : ICycle ι) (i : ι) (hD : 0 ≤ D) :
    (A.branch i).toFrame.weight (W i + D i) =
      algebraMap K F (algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ))) := by
  have he : residue a (W+D) i = residue a W i + ((D i).toNat : ℚ) := by
    have hn : 0 ≤ D i := hD i
    rw [← Int.cast_natCast,Int.toNat_of_nonneg hn]
    simp only [residue,Pi.add_apply,Int.cast_add]
    ring
  rw [← he]
  exact A.weight (W+D) i

def symbols [Algebra ℚ K] (G : U.Coordinates D i) (h : 0 ≤ D) (d : U.Connection) :
    d.row.Symbols D i (algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ))) where
  V := G.V
  l := ⟨G.l,G.ontoL,G.detectL h⟩
  s := ⟨G.s,G.ontoS,G.detectS h⟩
  o := ⟨G.o,G.ontoO,G.detectO h⟩
  first := by
    change ∀ (x : U.L.space), x ∈ U.L.cut D →
      (G.s (d.d₀.map x)).1 =
        algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ)) • G.l x
    intro x hx
    apply (G.left _ (d.d₀.preserves D h x hx) _).mpr
    intro j hj
    rw [d.first,Chart.first_left,map_smul,Pi.smul_apply]
    have hn := (A.branch i).adapted.normal (W i + D i) ((U.orderL D h _).mp hx j i hj)
    rw [show (A.branch i).chart.toFrame.weight (W i + D i) =
      algebraMap K F (algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ))) from
        weight_shift A W i h] at hn
    exact Chart.vanishes.transport_scalar _ hn ((G.scalar x hx _).mp rfl j hj)
  second := by
    change ∀ (y : U.S.space), y ∈ U.S.cut D → (G.s y).1 = 0 →
      G.o (d.d₁.map y) =
        algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ)) • (G.s y).2
    intro y hy hz
    apply (G.top _ (d.d₁.preserves D h y hy) _).mpr
    intro j hj
    rw [d.second,map_smul,Pi.smul_apply]
    have hl := (G.left y hy 0).mp hz j hj
    rw [map_zero,Pi.zero_apply,sub_zero] at hl
    have hn := (A.branch i).adapted.residue (W i + D i) (U.s y j)
      ((U.orderS D h _).mp hy j i hj) hl
    rw [show (A.branch i).chart.toFrame.weight (W i + D i) =
      algebraMap K F (algebraMap ℚ K (residue a W i + ((D i).toNat : ℚ))) from
        weight_shift A W i h] at hn
    exact Chart.vanishes.transport_scalar _ hn ((G.right y hy hz _).mp rfl j hj)

end Coordinates

variable {U}

theorem Connection.filtered [Algebra ℚ K] (d : U.Connection)
    (hp : ∀ i, 0 < residue a W i)
    (localData : ∀ B i, 0 ≤ B → Nonempty (U.Coordinates B i)) (h : 0 ≤ D) :
    NormalFiltration (residue a W) (d.row.row h) := by
  refine FlagRow.filtration (R := d.row) hp ?_ h
  intro B j hB
  obtain ⟨G⟩ := localData B j hB
  exact ⟨G.symbols hB d⟩

end QHD.Log.AffineFlags

#print axioms QHD.Log.AffineFlags.Coordinates.symbols
#print axioms QHD.Log.AffineFlags.Connection.filtered
