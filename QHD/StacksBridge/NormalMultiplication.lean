import QHD.StacksBridge.UntwistedSymbols
import QHD.Log.NormalScaling

/-! # Multiplying the untwisted normal generator by a twisted function

The section spaces are the ideal multiples inside O and S. The image
criterion constructs multiplication on these actual modules without a
choice of a local equation for the whole twist. -/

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

namespace FramedOpen

variable (B : FramedOpen ρ f E O S L atlas U)

theorem fits_product {n : H × H} {b : H}
    (hn : B.ringData.places.fits (Rows.fields P) 0 n)
    (hb : B.ringData.places.fits (Rows.volume P) W b) :
    B.ringData.places.fits (Rows.fields P) W (b • n) := by
  rw [B.ringData.places.fits_iff] at hn hb ⊢
  constructor
  · intro j hj
    exact (Rows.fields_test _ _ _).mpr (Chart.scaled_regular (atlas.det j)
      ((Rows.fields_test _ _ _).mp (hn.1 j hj)) ((Rows.volume_test _ _ _).mp (hb.1 j hj)))
  · intro C hC
    exact (Rows.fields_test _ _ _).mpr (Chart.scaled_regular
      (atlas.ordinaryDet C (B.ringData.places.ordinary hC))
      ((Rows.fields_test _ _ _).mp (hn.2 C hC)) ((Rows.volume_test _ _ _).mp (hb.2 C hC)))

def NormalResidue (W : ICycle ι) (i : ι)
    (x : fieldSections ρ f (twisted E S W) U.val)
    (z : fieldSections ρ f (twisted E O W) U.val) : Prop :=
  B.ringData.places.meets i →
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.left (W i) (B.fields.rep W x)) ∧
    (atlas.branch i).chart.vanishes ((atlas.branch i).chart.right (W i) (B.fields.rep W x) -
      (atlas.branch i).chart.top (W i) (B.functions.rep W z))

variable [O.IsCoherent] [S.IsCoherent] [L.IsCoherent]

theorem multiply_normal (hW : 0 ≤ W)
    (a : B.ringData.places.HasPair i) :
    ∃ m : fieldSections ρ f (twisted E O W) U.val →ₗ[K]
        fieldSections ρ f (twisted E S W) U.val, ∀ z, B.NormalResidue W i (m z) z := by
  by_cases hi : B.ringData.places.meets i
  · obtain ⟨g,hg,e⟩ := a
    let n := g.n
    have hn : B.ringData.places.fits (Rows.fields P) 0 n := by
      rw [B.ringData.places.fits_iff]
      exact ⟨fun j hj => (Rows.fields_test _ _ _).mpr (hg (.inl ⟨j,hj⟩)).normal,
        fun C hC => (Rows.fields_test _ _ _).mpr (hg (.inr ⟨C,hC⟩)).normal⟩
    have hl := (e hi).left
    have hr := (e hi).right
    have fit (z : fieldSections ρ f (twisted E O W) U.val) :=
      (B.functions.range_iff hW (B.functions.rep W z)).mp ⟨z,rfl⟩
    have lift (z : fieldSections ρ f (twisted E O W) U.val) :=
      (B.fields.range_iff hW _).mpr (B.fits_product hn (fit z))
    choose m hm using lift
    let l : fieldSections ρ f (twisted E O W) U.val →ₗ[K]
        fieldSections ρ f (twisted E S W) U.val :=
      { toFun := m
        map_add' := by
          intro z w
          apply B.fields.inj W
          rw [hm,map_add,add_smul,map_add,hm,hm]
        map_smul' := by
          intro c z
          apply B.fields.inj W
          change B.fields.rep W (m (c • z)) = B.fields.rep W (c • m z)
          rw [hm,map_smul,map_smul,hm,smul_assoc] }
    refine ⟨l,?_⟩
    intro z _
    have hb := ((B.ringData.places.fits_iff _ _ _).mp (fit z)).1 i hi
    have e : B.fields.rep W (l z) = B.functions.rep W z • n := hm z
    rw [e]
    exact Chart.scaled_residue (atlas.det i) ((Rows.volume_test _ _ _).mp hb) hl hr
  · exact ⟨0,fun _ h => (hi h).elim⟩

end FramedOpen

end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.FramedOpen.fits_product
#print axioms QHD.StacksBridge.OpenCech.FramedOpen.multiply_normal
