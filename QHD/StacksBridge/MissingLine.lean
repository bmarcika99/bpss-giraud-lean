import QHD.StacksBridge.ComponentPropagation
import QHD.StacksBridge.BranchLifts
import StacksFrontier.AlgebraicGeometry.ProjPolyChart.Cover

/-! # The chart condition on opens missing a component

No chart data are requested at a missed component. A point above such
an open would give a nonzero section of the diagonal conormal twist
by raising a standard homogeneous coordinate to its degree. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open Stacks.ProjectiveCohomology Stacks.AlgebraicGeometry.ProjTrivialization
open scoped ModuleCat.Algebra

universe u v w

namespace QHD.StacksBridge
open QHD.Numerical QHD.Geometry QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)} {E : ι → X.IdealSheafData}
    {O S L : X.Modules}

namespace EmbeddedLine

attribute [local instance] MvPolynomial.gradedAlgebra ProjectiveSpectrum.isPrime
variable (Y : EmbeddedLine ρ f) {V : X.Opens}

private theorem nonzero_at_point (x : Y.patch V) (q : ℕ) :
    ∃ z : Γ(Y.push (q : ℤ),V), z ≠ 0 := by
  let T (k : Fin (1 + 1)) := Proj.basicOpen (polyGrading K 1) (MvPolynomial.X k)
  have hc : ⨆ k, T k = ⊤ :=
    Stacks.AlgebraicGeometry.ProjPolyChart.iSup_basicOpen_X_eq_top K 1
  have ht : x.val ∈ (⨆ k, T k) := hc.ge (Set.mem_univ _)
  obtain ⟨k,hk⟩ := Opens.mem_iSup.mp ht
  let a : MvPolynomial (Fin (1 + 1)) K := MvPolynomial.X k
  have ha : a ∈ polyGrading K 1 1 :=
    Stacks.AlgebraicGeometry.ProjPolyChart.X_mem_one K 1 k
  have hq : a ^ q ∈ polyGrading K 1 q := by
    simpa only [mul_one] using pow_toNat_mem (polyGrading K 1) ha q
  let z : moduleSections (polyGrading K 1) (twistGrading (polyGrading K 1) (q : ℤ))
      (Y.patch V) :=
    ⟨fun _ => LocalizedModule.mk (a ^ q) 1,
      fun v => ⟨Y.patch V, v.property, 𝟙 _, 0, a ^ q, 1, by
        change a ^ q ∈ integerGrading (polyGrading K 1) (((0 : ℕ) : ℤ) + (q : ℤ))
        rw [Nat.cast_zero,zero_add]
        exact mem_integerGrading_natCast (polyGrading K 1) hq,
        SetLike.one_mem_graded (polyGrading K 1),fun p => p.val.isPrime.one_notMem,
        fun _ => rfl⟩⟩
  letI : Nontrivial (LocalValue x.val) :=
    IsLocalization.AtPrime.nontrivial (LocalValue x.val) x.val.asHomogeneousIdeal.toIdeal
  have hu : IsUnit (Localization.mk (a ^ q) 1 : LocalValue x.val) := by
    rw [Localization.mk_one_eq_algebraMap]
    exact IsLocalization.map_units _ (⟨a ^ q,
      x.val.asHomogeneousIdeal.toIdeal.primeCompl.pow_mem hk q⟩ :
        x.val.asHomogeneousIdeal.toIdeal.primeCompl)
  refine ⟨z,fun hz => hu.ne_zero ?_⟩
  exact congrArg (fun s : Γ(Y.push (q : ℤ),V) => Y.value (q : ℤ) V s x) hz

theorem chart_of_zero {q : ℤ} (hq : 0 ≤ q) (h : ∀ z : Γ(Y.push q,V), z = 0) :
    Y.InChart V := by
  refine ⟨0,?_⟩
  intro p hp
  have h' : ∀ z : Γ(Y.push (q.toNat : ℤ),V), z = 0 := by
    rw [Int.toNat_of_nonneg hq]
    exact h
  obtain ⟨z,hz⟩ := Y.nonzero_at_point (V := V) ⟨p,hp⟩ q.toNat
  exact (hz (h' z)).elim

end EmbeddedLine

namespace OpenCech.RationalPair

variable [Algebra ℚ K] {H : Type w} [Field H] [Algebra K H] {P : Plane K H}
    {a : RCycle ι} {atlas : Atlas P a} {U : X.affineOpens}
    [O.IsCoherent] {M : Intersection ι} {Y : ι → EmbeddedLine ρ f}
    {C : RationalPair ρ f E O S L atlas}

private theorem missed (B : FramedOpen ρ f E O S L atlas U)
    (s : SingleRestrictions Y E M O) (i : ι) (hi : ¬ B.ringData.places.meets i) :
    (Y i).InChart U.val := by
  have hn : M.entry i i < 0 := by
    let x : RCycle ι := fun k => if k = i then 1 else 0
    have hx : x ≠ 0 := fun e => by simpa [x] using congrFun e i
    have h := M.negDef x hx
    simp [x,ite_mul,mul_ite] at h
    exact_mod_cast h
  obtain ⟨e⟩ := s i i
  apply (Y i).chart_of_zero (q := -M.entry i i) (by omega)
  intro z
  obtain ⟨y,rfl⟩ := (sectionsIso e U.val).surjective z
  have hy : y = 0 := B.functions.missing (basis_nonneg i) hi y
  rw [hy,map_zero]

theorem LocalLifts.charts (l : C.LocalLifts Y) (s : SingleRestrictions Y E M O) :
    C.Charts Y := by
  intro i
  constructor
  · by_cases hi : C.left.ringData.places.meets i
    · exact (l.left i hi).1
    · exact missed C.left s i hi
  · by_cases hi : C.right.ringData.places.meets i
    · exact (l.right i hi).1
    · exact missed C.right s i hi

end OpenCech.RationalPair
end QHD.StacksBridge

#print axioms QHD.StacksBridge.EmbeddedLine.chart_of_zero
#print axioms QHD.StacksBridge.OpenCech.RationalPair.LocalLifts.charts
