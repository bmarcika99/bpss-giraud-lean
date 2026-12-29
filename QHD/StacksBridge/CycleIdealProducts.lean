import QHD.StacksBridge.ExceptionalThickenings

/-!
# Products of exceptional ideal sheaves acting on a module

The twist by an effective Cartier cycle is represented by the actual ideal
multiple. Multiplication by a second ideal is compatible with multiplication
of the ideal data. The construction below works even without invertibility;
identifying the multiples with tensor twists of line bundles is a separate
step. No extra Stacks module is imported.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open Stacks.Algebraization
open scoped AlgebraicGeometry

universe u

namespace QHD.StacksBridge

variable {X : Scheme.{u}}

/-- The submodule I F. -/
abbrev cycleSubmodule (I : X.IdealSheafData) (F : X.Modules) : F.Submodule :=
  idealPowerMultiple I 1 F

/-- For an effective Cartier ideal, this is the usual negative twist of F
when F is locally free. The definition itself makes sense for any F. -/
abbrev cycleTwist (I : X.IdealSheafData) (F : X.Modules) : X.Modules :=
  (cycleSubmodule I F).toSheafOfModules

abbrev cycleTwistι (I : X.IdealSheafData) (F : X.Modules) : cycleTwist I F ⟶ F :=
  (cycleSubmodule I F).ι

instance mono_cycleTwistι (I : X.IdealSheafData) (F : X.Modules) :
    Mono (cycleTwistι I F) :=
  Scheme.Modules.mono_submodule_ι (cycleSubmodule I F)

abbrev cycleQuotient (I : X.IdealSheafData) (F : X.Modules) : X.Modules :=
  idealPowerQuotient I 1 F

/-- Membership in a subsheaf is affine-local. In particular subsheaves
agree if their section submodules agree on every affine open. -/
private theorem submodule_le_of_affine {F : X.Modules} (P Q : F.Submodule)
    (h : ∀ U : X.affineOpens,
      P.toSubmodule.obj (op U.val) ≤ Q.toSubmodule.obj (op U.val)) : P ≤ Q := by
  apply SheafOfModules.Submodule.le_iff.mpr
  apply PresheafOfModules.Submodule.le_iff.mpr
  intro U s hs
  obtain ⟨V, rfl⟩ : ∃ V : X.Opens, op V = U := ⟨U.unop, rfl⟩
  refine Stacks.Algebraization.mem_submodule_of_affine Q V s ?_
  intro W j
  exact h W (P.toSubmodule.map_mem j.op hs)

private theorem submodule_eq_of_affine {F : X.Modules} (P Q : F.Submodule)
    (h : ∀ U : X.affineOpens,
      P.toSubmodule.obj (op U.val) = Q.toSubmodule.obj (op U.val)) : P = Q :=
  le_antisymm (submodule_le_of_affine P Q fun U => (h U).le)
    (submodule_le_of_affine Q P fun U => (h U).ge)

/-! Keep the actual section-ring object of the sheaf throughout the
linear algebra. In particular do not create a second Module instance over
Γ(X,U). No categorical monomorphism is needed to compute linear ranges. -/

section Sectionwise

set_option backward.isDefEq.respectTransparency.types false

private abbrev sectionRing (U : X.Opens) : Type u :=
  X.ringCatSheaf.obj.obj (op U)

private abbrev sectionIdeal (I : X.IdealSheafData) (U : X.affineOpens) :
    Ideal (sectionRing (X := X) U.val) := I.ideal U

private abbrev sectionSubmodule {F : X.Modules} (N : F.Submodule) (U : X.Opens) :
    Submodule (sectionRing (X := X) U) (F.val.obj (op U)) :=
  N.toSubmodule.obj (op U)

private abbrev sectionsMap {F G : X.Modules} (f : F ⟶ G) (U : X.Opens) :
    (F.val.obj (op U)) →ₗ[sectionRing (X := X) U] (G.val.obj (op U)) :=
  (f.val.app (op U)).hom

private abbrev subsheafIncl {F : X.Modules} (N : F.Submodule) :
    (N.toSheafOfModules : X.Modules) ⟶ F := N.ι

private abbrev compositeInclusions {F : X.Modules} (N : F.Submodule)
    (P : (N.toSheafOfModules : X.Modules).Submodule) :
    (P.toSheafOfModules : X.Modules) ⟶ F :=
  subsheafIncl (X := X) (F := (N.toSheafOfModules : X.Modules)) P ≫
    subsheafIncl (X := X) (F := F) N

-- Use the sectionwise subtype inclusion, not a categorical image of it.
private theorem range_sectionsMap_ι {F : X.Modules} (N : F.Submodule) (U : X.Opens) :
    LinearMap.range (sectionsMap (subsheafIncl (X := X) (F := F) N) U) =
      sectionSubmodule (X := X) (F := F) N U := by
  exact Submodule.range_subtype (N.toSubmodule.obj (op U))

-- Keep N and P variable and compute a linear range, with no Mono constraint.
private theorem range_composite_inclusions {F : X.Modules} (N : F.Submodule)
    (P : (N.toSheafOfModules : X.Modules).Submodule) (U : X.Opens) :
    LinearMap.range (sectionsMap (compositeInclusions (X := X) (F := F) N P) U) =
      (sectionSubmodule (X := X) (F := (N.toSheafOfModules : X.Modules)) P U).map
        (sectionsMap (subsheafIncl (X := X) (F := F) N) U) := by
  let a := sectionsMap (subsheafIncl (X := X) (F := (N.toSheafOfModules : X.Modules)) P) U
  let b := sectionsMap (subsheafIncl (X := X) (F := F) N) U
  change LinearMap.range (b.comp a) = _
  exact (LinearMap.range_comp a b).trans
    (congrArg (Submodule.map b)
      (range_sectionsMap_ι (X := X) (F := (N.toSheafOfModules : X.Modules)) P U))

private theorem sectionSubmodule_cycle {F : X.Modules} [F.IsQuasicoherent]
    (I : X.IdealSheafData) (U : X.affineOpens) :
    sectionSubmodule (X := X) (F := F) (cycleSubmodule I F) U.val =
      sectionIdeal (X := X) I U • (⊤ : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val))) := by
  have h : (cycleSubmodule I F).toSubmodule.obj (op U.val) =
      (sectionIdeal (X := X) I U) ^ 1 • (⊤ : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val))) :=
    Stacks.AlgebraicGeometry.IdealPowerComparison.obj_idealPowerMultiple I 1 F U
  -- Use the commutative-ring presentation to prove the ideal power identity.
  -- Transport this equality, rather than asking for a Monoid instance on
  -- the RingCat presentation of the sections.
  have hpow : (I.ideal U) ^ 1 = I.ideal U := pow_one _
  exact h.trans (congrArg (fun K : Ideal (sectionRing (X := X) U.val) =>
    K • (⊤ : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val)))) hpow)

/-- On an affine chart the image of I N in F is I(U) times N(U). -/
private theorem range_ideal_multiple {F : X.Modules} (N : F.Submodule)
    (I : X.IdealSheafData) (hN : (N.toSheafOfModules : X.Modules).IsQuasicoherent)
    (U : X.affineOpens) :
    LinearMap.range (sectionsMap
      (compositeInclusions (X := X) (F := F) N
        (cycleSubmodule I (N.toSheafOfModules : X.Modules))) U.val) =
      sectionIdeal (X := X) I U • sectionSubmodule (X := X) (F := F) N U.val := by
  letI : (N.toSheafOfModules : X.Modules).IsQuasicoherent := hN
  let b := sectionsMap (subsheafIncl (X := X) (F := F) N) U.val
  let T : Submodule (sectionRing (X := X) U.val)
      ((N.toSheafOfModules : X.Modules).val.obj (op U.val)) := ⊤
  have hP := sectionSubmodule_cycle (X := X)
    (F := (N.toSheafOfModules : X.Modules)) I U
  calc
    _ = (sectionSubmodule (X := X) (F := (N.toSheafOfModules : X.Modules))
        (cycleSubmodule I (N.toSheafOfModules : X.Modules)) U.val).map b :=
      range_composite_inclusions (X := X) (F := F) N
        (cycleSubmodule I (N.toSheafOfModules : X.Modules)) U.val
    _ = (sectionIdeal (X := X) I U • T).map b := congrArg (Submodule.map b) hP
    _ = sectionIdeal (X := X) I U • T.map b :=
      Submodule.map_smul'' (sectionIdeal (X := X) I U) T b
    _ = sectionIdeal (X := X) I U • LinearMap.range b :=
      congrArg (fun S : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val)) =>
        sectionIdeal (X := X) I U • S) (Submodule.map_top b)
    _ = _ := congrArg (fun S : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val)) =>
        sectionIdeal (X := X) I U • S) (range_sectionsMap_ι (X := X) (F := F) N U.val)

private theorem sectionIdeal_mul (I J : X.IdealSheafData) (U : X.affineOpens) :
    sectionIdeal (X := X) (I * J) U = sectionIdeal (X := X) I U * sectionIdeal (X := X) J U := rfl

end Sectionwise

/-- The iterated inclusion I(JF) -> JF -> F. -/
abbrev iteratedTwistι (I J : X.IdealSheafData) (F : X.Modules) :
    cycleTwist I (cycleTwist J F) ⟶ F :=
  cycleTwistι I (cycleTwist J F) ≫ cycleTwistι J F

instance mono_iteratedTwistι (I J : X.IdealSheafData) (F : X.Modules) :
    Mono (iteratedTwistι I J F) := by
  exact mono_comp (cycleTwistι I (cycleTwist J F)) (cycleTwistι J F)

set_option backward.isDefEq.respectTransparency.types false in
/-- The two ideal products define the same subsheaf of F, not just
isomorphic abstract modules. -/
theorem range_iteratedTwist_eq_product (I J : X.IdealSheafData) (F : X.Modules)
    [F.IsQuasicoherent] :
    Scheme.Modules.rangeSubmodule (iteratedTwistι I J F) = cycleSubmodule (I * J) F := by
  apply submodule_eq_of_affine
  intro U
  let T : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val)) := ⊤
  have hJ := sectionSubmodule_cycle (X := X) (F := F) J U
  have hIJ := sectionSubmodule_cycle (X := X) (F := F) (I * J) U
  calc
    _ = LinearMap.range (sectionsMap (iteratedTwistι I J F) U.val) :=
      Scheme.Modules.rangeSubmodule_obj (iteratedTwistι I J F) (op U.val)
    _ = sectionIdeal (X := X) I U • sectionSubmodule (X := X) (F := F) (cycleSubmodule J F) U.val :=
      range_ideal_multiple (X := X) (F := F) (cycleSubmodule J F) I
        (Stacks.AlgebraicGeometry.IdealPowerComparison.isQuasicoherent_idealPowerMultiple J 1 F) U
    _ = sectionIdeal (X := X) I U • (sectionIdeal (X := X) J U • T) :=
      congrArg (fun S : Submodule (sectionRing (X := X) U.val) (F.val.obj (op U.val)) =>
        sectionIdeal (X := X) I U • S) hJ
    _ = (sectionIdeal (X := X) I U * sectionIdeal (X := X) J U) • T := (Submodule.mul_smul (I := sectionIdeal (X := X) I U) (J := sectionIdeal (X := X) J U) (N := T)).symm
    _ = sectionIdeal (X := X) (I * J) U • T :=
      congrArg (fun K : Ideal (sectionRing (X := X) U.val) => K • T) (sectionIdeal_mul I J U).symm
    _ = _ := hIJ.symm

private def isoOfRangeEq {F G : X.Modules} (j : G ⟶ F) [Mono j]
    (N : F.Submodule) (h : Scheme.Modules.rangeSubmodule j = N) : G ≅ N.toSheafOfModules := by
  subst N
  exact Scheme.Modules.rangeSubmoduleIso j

private theorem isoOfRangeEq_hom_ι {F G : X.Modules} (j : G ⟶ F) [Mono j]
    (N : F.Submodule) (h : Scheme.Modules.rangeSubmodule j = N) :
    (isoOfRangeEq j N h).hom ≫ (N.ι : (N.toSheafOfModules : X.Modules) ⟶ F) = j := by
  subst N
  exact Scheme.Modules.rangeSubmoduleIso_hom_ι j

/-- Canonical identification of the iterated multiple with the product
multiple, preserving its inclusion into F. -/
def productTwistIso (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    cycleTwist I (cycleTwist J F) ≅ cycleTwist (I * J) F :=
  isoOfRangeEq (iteratedTwistι I J F) (cycleSubmodule (I * J) F)
    (range_iteratedTwist_eq_product I J F)

@[reassoc]
theorem productTwistIso_hom_ι (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    (productTwistIso I J F).hom ≫ cycleTwistι (I * J) F = iteratedTwistι I J F :=
  isoOfRangeEq_hom_ι (iteratedTwistι I J F) (cycleSubmodule (I * J) F)
    (range_iteratedTwist_eq_product I J F)

/-- The actual inclusion of the product twist into the previous twist. -/
def cycleStepInclusion (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    cycleTwist (I * J) F ⟶ cycleTwist J F :=
  (productTwistIso I J F).inv ≫ cycleTwistι I (cycleTwist J F)

@[reassoc]
theorem cycleStepInclusion_comp_ι (I J : X.IdealSheafData) (F : X.Modules) [F.IsQuasicoherent] :
    cycleStepInclusion I J F ≫ cycleTwistι J F = cycleTwistι (I * J) F := by
  calc
    _ = (productTwistIso I J F).inv ≫ iteratedTwistι I J F := Category.assoc _ _ _
    _ = _ := by rw [← productTwistIso_hom_ι I J F, Iso.inv_hom_id_assoc]

end QHD.StacksBridge

#print axioms QHD.StacksBridge.range_iteratedTwist_eq_product
#print axioms QHD.StacksBridge.productTwistIso
#print axioms QHD.StacksBridge.productTwistIso_hom_ι
#print axioms QHD.StacksBridge.cycleStepInclusion_comp_ι
