import QHD.StacksBridge.DerivedFirstEdge

/-! # Dimension shifting across a left exact functor

A square of short exact sequences over P need not be a morphism to a
short exact sequence in the base category. Use the triangle of RP on
the target side. Orthogonality identifies the third arrow of the
triangle morphism with the specified map on quotients.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u v

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 360000

section Triangles

variable {B : Type*} [Category* B] [Abelian B] [HasDerivedCategory B]

theorem complete_comparison {S T : Triangle (DerivedCategory.Plus B)}
    (hs : S ∈ distTriang _) (ht : T ∈ distTriang _)
    [S.obj₁.IsLE 0] [T.obj₃.IsGE 0]
    (a : S.obj₁ ⟶ T.obj₁) (b : S.obj₂ ⟶ T.obj₂) (c : S.obj₃ ⟶ T.obj₃)
    (l : S.mor₁ ≫ b = a ≫ T.mor₁) (r : S.mor₂ ≫ c = b ≫ T.mor₂) :
    S.mor₃ ≫ a⟦(1 : ℤ)⟧' = c ≫ T.mor₃ := by
  obtain ⟨d, hd, he⟩ := complete_distinguished_triangle_morphism S T hs ht a b l
  obtain ⟨k, hk⟩ := S.yoneda_exact₃ hs (d - c) (by rw [Preadditive.comp_sub, hd, r, sub_self])
  let t := DerivedCategory.Plus.TStructure.t (C := B)
  haveI : t.IsLE (S.obj₁⟦(1 : ℤ)⟧) (-1) := t.isLE_shift S.obj₁ 0 1 (-1) (by decide)
  have hk₀ : k = 0 := t.zero k (-1) 0 (by decide)
  have ed : d = c := sub_eq_zero.mp (hk.trans (by rw [hk₀, comp_zero]))
  rw [← ed]
  exact he

end Triangles

section Shift

variable {R : Type u} [Ring R]
  {A B C A' B' C' : ModuleCat.{v} R}

/-- The diagram chase needs surjectivity only in the middle column. -/
theorem quotient_map_bijective
    (g : B ⟶ C) (d : C ⟶ A) (g' : B' ⟶ C') (d' : C' ⟶ A')
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C')
    (ex : Function.Exact g d) (ex' : Function.Exact g' d')
    (onto : Function.Surjective d) (onto' : Function.Surjective d')
    (hg : g ≫ c = b ≫ g') (hd : c ≫ d' = d ≫ a)
    (hb : Function.Surjective b) (hc : Function.Bijective c) :
    Function.Bijective a := by
  have step (x : C) : d' (c x) = a (d x) := ConcreteCategory.congr_hom hd x
  constructor
  · have ker (z : A) (hz : a z = 0) : z = 0 := by
      obtain ⟨x, rfl⟩ := onto z
      obtain ⟨y, hy⟩ := (ex' (c x)).mp ((step x).trans hz)
      obtain ⟨w, rfl⟩ := hb y
      exact (ex x).mpr ⟨w, hc.1 ((show c (g w) = g' (b w) from
        ConcreteCategory.congr_hom hg w).trans hy)⟩
    intro x y he
    apply sub_eq_zero.mp
    apply ker
    exact (map_sub a.hom x y).trans (sub_eq_zero.mpr he)
  · intro y
    obtain ⟨z, rfl⟩ := onto' y
    obtain ⟨x, rfl⟩ := hc.2 z
    exact ⟨d x, (step x).symm⟩

attribute [local instance] HasDerivedCategory.standard

variable {S T : Triangle (DerivedCategory (ModuleCat.{v} R))}

theorem shift_comparison_bijective (hs : S ∈ distTriang _) (ht : T ∈ distTriang _)
    (m : S ⟶ T) (i j : ℤ) (hij : i + 1 = j)
    (hs₀ : (DerivedCategory.homologyFunctor _ j).map S.mor₁ = 0)
    (ht₀ : (DerivedCategory.homologyFunctor _ j).map T.mor₁ = 0)
    (hb : Function.Surjective ((DerivedCategory.homologyFunctor _ i).map m.hom₂))
    (hc : Function.Bijective ((DerivedCategory.homologyFunctor _ i).map m.hom₃)) :
    Function.Bijective ((DerivedCategory.homologyFunctor _ j).map m.hom₁) := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{v} R)
  let d := DerivedCategory.HomologySequence.δ S i j hij
  let d' := DerivedCategory.HomologySequence.δ T i j hij
  haveI : Epi d := (ShortComplex.exact_iff_epi _ hs₀).mp
    (DerivedCategory.HomologySequence.exact₁ S hs i j hij)
  haveI : Epi d' := (ShortComplex.exact_iff_epi _ ht₀).mp
    (DerivedCategory.HomologySequence.exact₁ T ht i j hij)
  refine quotient_map_bijective ((H i).map S.mor₂) d ((H i).map T.mor₂) d'
    ((H j).map m.hom₁) ((H i).map m.hom₂) ((H i).map m.hom₃) ?_ ?_
    ((ModuleCat.epi_iff_surjective d).mp inferInstance)
    ((ModuleCat.epi_iff_surjective d').mp inferInstance) ?_ ?_ hb hc
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (DerivedCategory.HomologySequence.exact₃ S hs i j hij)
  · exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (DerivedCategory.HomologySequence.exact₃ T ht i j hij)
  · rw [← Functor.map_comp, ← Functor.map_comp, m.comm₂]
  · exact (H 0).homologySequenceδ_naturality m i j hij

end Shift

end QHD.StacksBridge.HodgeComparison
