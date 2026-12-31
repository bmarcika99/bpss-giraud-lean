import QHD.StacksBridge.SingularRestriction

/-! # The constant zero-cochain

The mass of a rational zero-chain is the sum of its coefficients.
Factor through the free module on components to kill boundaries.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace QHD.StacksBridge.HodgeComparison

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 350000

open TopologicalSpace Opposite

open QHD.Deformation.RationalHomology
open scoped Simplicial

variable (V : TopCat.{0})

abbrev zeroSimplex (x : V) : (TopCat.toSSet.obj V) _⦋0⦌ :=
  (TopCat.toSSetObjEquiv V _).symm (ContinuousMap.const _ x)

abbrev vertexMap (s : (TopCat.toSSet.obj V) _⦋0⦌) :=
  V.ιSingularChainComplex (R := ModuleCat.of ℚ ℚ) s

def rawMass : (singularQ.obj V).X 0 ⟶ ModuleCat.of ℚ ℚ :=
  SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj V) (ModuleCat.of ℚ ℚ) ≫
    Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℚ ℚ))

theorem vertex_mass (s : (TopCat.toSSet.obj V) _⦋0⦌) :
    vertexMap V s ≫ rawMass V = 𝟙 _ := by
  let X := TopCat.toSSet.obj V
  change X.ιChainComplex s ≫ SSet.π₀.fromChainComplexXZero X (ModuleCat.of ℚ ℚ) ≫
    Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℚ ℚ)) = _
  rw [← Category.assoc, SSet.π₀.comp_fromChainComplexXZero, Sigma.ι_comp_desc]

theorem boundary_mass : (singularQ.obj V).d 1 0 ≫ rawMass V = 0 := by
  let X := TopCat.toSSet.obj V
  change (X.chainComplex (ModuleCat.of ℚ ℚ)).d 1 0 ≫
    SSet.π₀.fromChainComplexXZero X (ModuleCat.of ℚ ℚ) ≫
      Sigma.desc (fun _ => 𝟙 (ModuleCat.of ℚ ℚ)) = _
  rw [← Category.assoc, SSet.π₀.d_fromChainComplexXZero, zero_comp]
  rfl

abbrev mass : (chains V).X 0 ⟶ ModuleCat.of ℚ ℚ :=
  (singularDegreeIso V 0).hom ≫ rawMass V

theorem d_mass : (chains V).d 1 0 ≫ mass V = 0 := by
  have h₀ : ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) := rfl
  have h₁ : ComplexShape.embeddingUpNat.op.f 1 = (1 : ℤ) := rfl
  unfold mass singularDegreeIso chains
  rw [HomologicalComplex.extend_d_eq _ _ h₁ h₀]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, boundary_mass, comp_zero]

abbrev vertex (x : V) : ModuleCat.of ℚ ℚ ⟶ (chains V).X 0 :=
  vertexMap V (zeroSimplex V x) ≫ (singularDegreeIso V 0).inv

theorem vertex_section (x : V) : vertex V x ≫ mass V = 𝟙 _ := by
  unfold vertex mass
  rw [Category.assoc, Iso.inv_hom_id_assoc, vertex_mass]

variable {V} {W : TopCat.{0}}

theorem rawMass_natural (f : V ⟶ W) :
    (singularQ.map f).f 0 ≫ rawMass W = rawMass V := by
  apply TopCat.singularChainComplexX_hom_ext (X := V) (R := ModuleCat.of ℚ ℚ) (n := 0)
  intro s
  rw [← Category.assoc, TopCat.ι_singularChainComplexMap f]
  exact (vertex_mass W ((TopCat.toSSet.map f).app _ s)).trans (vertex_mass V s).symm

theorem mass_natural (f : V ⟶ W) : (chainPush f).f 0 ≫ mass W = mass V := by
  have h₀ : ComplexShape.embeddingUpNat.op.f 0 = (0 : ℤ) := rfl
  unfold chainPush mass singularDegreeIso
  rw [HomologicalComplex.extendMap_f _ _ h₀]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, rawMass_natural]

variable {L : Type} [Field L] [CharZero L]

def constC (V : TopCat.{0}) (a : L) : SCo L V 0 :=
  (LinearMap.toSpanSingleton ℚ L a).comp (mass V).hom

theorem constC_apply (a : L) (z : (chains V).X 0) :
    constC V a z = (mass V z : ℚ) • a := rfl

def constLinear (L : Type) [Field L] [CharZero L] (V : TopCat.{0}) :
    L →ₗ[L] SCo L V 0 where
  toFun := constC V
  map_add' a b := LinearMap.ext (fun z => smul_add (mass V z : ℚ) a b)
  map_smul' c a := LinearMap.ext (fun z => smul_comm (mass V z : ℚ) c a)

theorem constC_closed (V : TopCat.{0}) (a : L) : cob (constC V a) 1 = 0 := by
  apply LinearMap.ext
  intro z
  have e : (mass V ((chains V).d 1 0 z) : ℚ) = 0 :=
    congrArg (fun g : (chains V).X 1 ⟶ ModuleCat.of ℚ ℚ => g z) (d_mass V)
  change constC V a ((chains V).d 1 0 z) = 0
  rw [constC_apply, e, zero_smul]

theorem pullC_const (f : V ⟶ W) (a : L) : pullC f 0 (constC W a) = constC V a := by
  apply LinearMap.ext
  intro z
  exact congrArg (fun g : (chains V).X 0 ⟶ ModuleCat.of ℚ ℚ => (g z : ℚ) • a)
    (mass_natural f)

theorem constC_vertex (x : V) (a : L) : constC V a (vertex V x (1 : ℚ)) = a := by
  have e : (mass V (vertex V x (1 : ℚ)) : ℚ) = 1 :=
    congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ ModuleCat.of ℚ ℚ => g (1 : ℚ))
      (vertex_section V x)
  rw [constC_apply, e, one_smul]

theorem constC_injective (x : V) : Function.Injective (constC V (L := L)) := by
  intro a b h
  exact (constC_vertex x a).symm.trans
    ((LinearMap.congr_fun h _).trans (constC_vertex x b))

abbrev pointSpace : TopCat.{0} := TopCat.of Unit

theorem point_mass_vertex : mass pointSpace ≫ vertex pointSpace () = 𝟙 _ := by
  have e : rawMass pointSpace ≫ vertexMap pointSpace (zeroSimplex pointSpace ()) = 𝟙 _ := by
    apply TopCat.singularChainComplexX_hom_ext (X := pointSpace)
      (R := ModuleCat.of ℚ ℚ) (n := 0)
    intro s
    have hs : s = zeroSimplex pointSpace () := by
      apply (TopCat.toSSetObjEquiv pointSpace _).injective
      apply ContinuousMap.ext
      intro t
      exact Subsingleton.elim _ _
    change vertexMap pointSpace s ≫
      rawMass pointSpace ≫ vertexMap pointSpace (zeroSimplex pointSpace ()) =
        vertexMap pointSpace s ≫ 𝟙 _
    rw [← Category.assoc, vertex_mass, Category.id_comp, Category.comp_id, hs]
  unfold mass vertex
  rw [Category.assoc, ← Category.assoc (rawMass pointSpace), e, Category.id_comp,
    Iso.hom_inv_id]

theorem point_constants (a : SCo L pointSpace 0) : ∃ c : L, constC pointSpace c = a := by
  refine ⟨a (vertex pointSpace () (1 : ℚ)), ?_⟩
  apply LinearMap.ext
  intro z
  have e : vertex pointSpace () (mass pointSpace z) = z :=
    congrArg (fun g : (chains pointSpace).X 0 ⟶ (chains pointSpace).X 0 => g z)
      point_mass_vertex
  let v : ℚ →ₗ[ℚ] (chains pointSpace).X 0 := (vertex pointSpace ()).hom
  let r : ℚ := mass pointSpace z
  change r • a (v 1) = a z
  calc
    _ = a (r • v 1) := (map_smul a r (v 1)).symm
    _ = a (v (r • (1 : ℚ))) := congrArg a (map_smul v r (1 : ℚ)).symm
    _ = a z := by rw [smul_eq_mul, mul_one]; exact congrArg a e

end QHD.StacksBridge.HodgeComparison
