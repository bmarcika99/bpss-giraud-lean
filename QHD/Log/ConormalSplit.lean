import QHD.Log.NormalResidue

/-!
# The splitting for a smooth local equation

The statement uses the hsplit type of Stacks.LogPoles.shortExact_logPolesSequence
in StacksFrontier/RingTheory/DeRham/LogPolesComplex.lean at 0fda22615cc6.
That theorem also requires regularity on ordinary exterior powers.
No import of the Stacks de Rham subtree is needed for these two tests.
-/

noncomputable section

namespace QHD.Log

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def ConormalSplit (K : Type*) [Field K] {R : Type*} [CommRing R] [Algebra K R]
    (x : R) : Prop :=
  ∃ r : KaehlerDifferential K R →ₗ[R] R,
    r.comp (LinearMap.toSpanSingleton R (KaehlerDifferential K R)
      (KaehlerDifferential.D K R x)) = LinearMap.id

theorem conormalSplit_iff (x : R) :
    ConormalSplit K x ↔ ∃ δ : Derivation K R R, δ x = 1 := by
  constructor
  · rintro ⟨r,h⟩
    refine ⟨r.compDer (KaehlerDifferential.D K R),?_⟩
    have e := congrArg (fun l : R →ₗ[R] R => l 1) h
    change r (KaehlerDifferential.D K R x) = 1
    simpa only [LinearMap.comp_apply,LinearMap.toSpanSingleton_apply,
      one_smul,LinearMap.id_apply] using e
  · rintro ⟨δ,h⟩
    refine ⟨δ.liftKaehlerDifferential,?_⟩
    apply LinearMap.ext
    intro a
    rw [LinearMap.comp_apply,LinearMap.toSpanSingleton_apply,map_smul,
      Derivation.liftKaehlerDifferential_comp_D,h,smul_eq_mul,mul_one,LinearMap.id_apply]

/-- At a crossing both factors lie in the same proper ideal.
No derivation can take their product to 1. -/
theorem crossing_no_split (K : Type*) [Field K] [Algebra K R]
    {x y : R} {I : Ideal R} (hi : I ≠ ⊤) (hx : x ∈ I) (hy : y ∈ I) :
    ¬ ConormalSplit K (x*y) := by
  intro h
  obtain ⟨δ,hδ⟩ := (conormalSplit_iff _).mp h
  apply hi
  apply (Ideal.eq_top_iff_one I).mpr
  rw [← hδ,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact I.add_mem (I.mul_mem_right _ hx) (I.mul_mem_right _ hy)

variable {F : Type*} [Field F] [Algebra K F] {P : Plane K F}

namespace Transverse

def regularPart (U : Transverse P) : Derivation K U.R U.R := by
  let d : U.R →ₗ[K] U.R :=
    { toFun := fun a => ⟨U.δ a.val,U.regδ a.val a.property⟩
      map_add' := by
        intro a b
        exact Subtype.ext (map_add U.δ a.val b.val)
      map_smul' := by
        intro c a
        exact Subtype.ext (U.δ.map_smul c a.val) }
  refine Derivation.mk' d ?_
  intro a b
  apply Subtype.ext
  exact U.δ.leibniz a.val b.val

theorem conormalSplit (U : Transverse P) :
    ConormalSplit K (⟨U.x,U.x_mem⟩ : U.R) :=
  (conormalSplit_iff _).mpr ⟨U.regularPart,Subtype.ext U.dx⟩

end Transverse
end QHD.Log

#print axioms QHD.Log.crossing_no_split
#print axioms QHD.Log.Transverse.conormalSplit
