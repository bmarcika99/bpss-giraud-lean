import QHD.StacksBridge.EquationClass
import QHD.StacksBridge.NormalAssembly
import QHD.StacksBridge.NormalEquations

/-! # The affine quotient by the component equations

Evaluate the normal coefficients in the bases dual to the given
equations. The kernel, surjectivity and changes of basis are derived
for the actual sum of the pushed-forward line bundles.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical QHD.Log

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}
    {Y : ι → EmbeddedLine ρ f} {E : ι → X.IdealSheafData}
    {T : X.Modules} {U V : X.affineOpens} {i : ι}

structure NormalChart (Y : ι → EmbeddedLine ρ f) (E : ι → X.IdealSheafData)
    (U : X.affineOpens) where
  eqn : ∀ i, ComponentEquation E i U
  chart : ∀ i, (Y i).InChart U.val

namespace NormalChart

variable (G : NormalChart Y E U)

def restrictTo (h : V.val ≤ U.val) : NormalChart Y E V where
  eqn i := (G.eqn i).restrictTo (V := V) h
  chart i := (Y i).smaller (G.chart i) h

variable [(structureModule X).IsCoherent] (C : CartierConfiguration Y E M)

/-- Pick this isomorphism once per component, independently of the opens. -/
def conormalIso (i : ι) :
    onComponent E (structureModule X) (basisCycle i) i ≅ (Y i).push (-M.entry i i) :=
  Classical.choice (C.single i i)

theorem exists_generator (i : ι) :
    ∃ z : Γ((Y i).push (M.entry i i),U.val),
      (Y i).Dual ((G.eqn i).conormal (conormalIso C i)) z ∧
      ∀ s : Γ((Y i).push (M.entry i i),U.val), ∃ b : Γ(X,U.val), s = b • z :=
  (Y i).dual_exists U.property (G.chart i) (M.entry i i) _
    ((G.eqn i).conormal_generates (conormalIso C i))

def gen (i : ι) : Γ((Y i).push (M.entry i i),U.val) :=
  Classical.choose (G.exists_generator C i)

theorem pairing (i : ι) :
    (Y i).Dual ((G.eqn i).conormal (conormalIso C i)) (G.gen C i) :=
  (Classical.choose_spec (G.exists_generator C i)).1

theorem cyclic (i : ι) (s : Γ((Y i).push (M.entry i i),U.val)) :
    ∃ b : Γ(X,U.val), s = b • G.gen C i :=
  (Classical.choose_spec (G.exists_generator C i)).2 s

theorem gen_kernel (i : ι) (b : Γ(X,U.val)) :
    b • G.gen C i = 0 ↔ (G.eqn i).x ∣ b := by
  letI : IsClosedImmersion (Y i).j := (Y i).closed
  rw [(G.pairing C i).annihilator,← (G.eqn i).ideal,← C.ideal i,
    (Y i).j.ker_apply,RingHom.mem_ker] <;> rfl

theorem gen_res (h : V.val ≤ U.val) (i : ι) :
    res ((Y i).push (M.entry i i)) h (G.gen C i) =
      (G.restrictTo (V := V) h).gen C i := by
  have ep := (G.pairing C i).restrict h
  rw [← (G.eqn i).conormal_restrict (conormalIso C i) (V := V) h] at ep
  exact ep.unique ((G.restrictTo (V := V) h).pairing C i)

theorem gen_change (G' : NormalChart Y E U) {b : Γ(X,U.val)}
    (hb : (G'.eqn i).x = b * (G.eqn i).x) : b • G'.gen C i = G.gen C i := by
  have ep := G'.pairing C i
  rw [(G.eqn i).conormal_change (conormalIso C i) hb] at ep
  exact ep.change.unique (G.pairing C i)

def coefficients : (ι → Γ(X,U.val)) →ₗ[Γ(X,U.val)] NormalAssembly.Tuple Y M U.val where
  toFun a i := a i • G.gen C i
  map_add' a b := funext fun i => add_smul (a i) (b i) (G.gen C i)
  map_smul' c a := funext fun i => mul_smul c (a i) (G.gen C i)

def quotient : (ι → Γ(X,U.val)) →ₗ[Γ(X,U.val)] Γ(normalSum Y M,U.val) :=
  (NormalAssembly.pack Y M U.val).comp (G.coefficients C)

theorem onto : Function.Surjective (G.quotient C) := by
  intro s
  obtain ⟨t,ht⟩ := NormalAssembly.pack_onto Y M U.val s
  choose b hb using fun i => G.cyclic C i (t i)
  have he : G.coefficients C b = t := funext fun i => (hb i).symm
  exact ⟨b,(congrArg (NormalAssembly.pack Y M U.val) he).trans ht⟩

theorem zero (a : ι → Γ(X,U.val)) :
    G.quotient C a = 0 ↔ ∀ i, (G.eqn i).x ∣ a i := by
  change NormalAssembly.pack Y M U.val (G.coefficients C a) = 0 ↔ _
  rw [NormalAssembly.pack_zero]
  exact forall_congr' fun i => G.gen_kernel C i (a i)

variable [Algebra K Γ(X,U.val)]

def affine (δ : Γ(T,U.val) →ₗ[Γ(X,U.val)] Derivation K Γ(X,U.val) Γ(X,U.val)) :
    AffineNormal ι K Γ(X,U.val) Γ(T,U.val) Γ(normalSum Y M,U.val) where
  x i := (G.eqn i).x
  fields := δ
  quotient := G.quotient C
  onto := G.onto C
  zero := G.zero C

/-- The extra Leibniz term is killed by the annihilator of the normal generator. -/
theorem derivative_independent (G' : NormalChart Y E U) (i : ι)
    (δ : Derivation K Γ(X,U.val) Γ(X,U.val)) :
    δ (G.eqn i).x • G.gen C i = δ (G'.eqn i).x • G'.gen C i := by
  obtain ⟨b,hb⟩ := (G.eqn i).multiple (G'.eqn i)
  have main : (b * δ (G.eqn i).x) • G'.gen C i = δ (G.eqn i).x • G.gen C i := by
    rw [mul_comm,mul_smul,G.gen_change C G' hb]
  have kill : ((G.eqn i).x * δ b) • G'.gen C i = 0 := by
    apply (G'.gen_kernel C i _).mpr
    exact dvd_trans (((G'.eqn i).ideal _).mp (((G.eqn i).ideal _).mpr (dvd_refl _)))
      (dvd_mul_right _ _)
  rw [hb,Derivation.leibniz,smul_eq_mul,smul_eq_mul,add_smul,main,kill,add_zero]

end NormalChart
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.NormalChart.affine
#print axioms QHD.StacksBridge.OpenCech.NormalChart.gen_res
#print axioms QHD.StacksBridge.OpenCech.NormalChart.derivative_independent
