import QHD.Algebra.Kernel

/-! Principal intersection matrices and their kernels.  The vertex type of
an induced subgraph is a finite subtype, not a renumbered list.  Negative
definiteness is proved by extending a rational cycle by zero. -/

namespace QHD.Numerical.Intersection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Extend a function on a finite subset by zero. -/
def extendZero {K : Type*} [Zero K] (s : Finset ι) (x : s → K) (i : ι) : K :=
  if h : i ∈ s then x ⟨i,h⟩ else 0

@[simp] theorem extendZero_inside {K : Type*} [Zero K] (s : Finset ι)
    (x : s → K) (i : s) : extendZero s x i.val = x i := by
  simp [extendZero, i.property]

@[simp] theorem extendZero_outside {K : Type*} [Zero K] (s : Finset ι)
    (x : s → K) (i : ι) (hi : i ∉ s) : extendZero s x i = 0 := by
  simp [extendZero, hi]

/-- A sum involving the zero extension can be restricted to the subset. -/
theorem sum_mul_extendZero {K : Type*} [Field K] (s : Finset ι) (x : s → K)
    (f : ι → K) :
    (∑ i, f i * extendZero s x i) = ∑ i : s, f i.val * x i := by
  classical
  calc
    (∑ i, f i * extendZero s x i) = ∑ i ∈ s, f i * extendZero s x i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ s)
      intro i _ hi
      simp [hi]
    _ = ∑ i : s, f i.val * extendZero s x i.val := by
      symm
      exact Finset.sum_finset_coe (fun i => f i * extendZero s x i) s
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [extendZero_inside]

/-- Every principal submatrix of a negative definite intersection matrix is
negative definite. The construction also works for the empty subset. -/
def principal (M : Intersection ι) (s : Finset ι) : Intersection s where
  entry i j := M.entry i.val j.val
  symm i j := M.symm i.val j.val
  offdiag i j h := M.offdiag i.val j.val (fun he => h (Subtype.ext he))
  negDef := by
    classical
    intro x hx
    let y : RCycle ι := extendZero s x
    have hy : y ≠ 0 := by
      intro he
      apply hx
      funext i
      have hh := congrFun he i.val
      change y i.val = 0 at hh
      simpa [y] using hh
    have hneg := M.negDef y hy
    have hq : (∑ i, y i * (∑ j, (M.entry i j : ℚ) * y j)) =
        ∑ i : s, x i * (∑ j : s, (M.entry i.val j.val : ℚ) * x j) := by
      calc
        (∑ i, y i * (∑ j, (M.entry i j : ℚ) * y j)) =
            ∑ i, (∑ j, (M.entry i j : ℚ) * y j) * y i := by
          apply Finset.sum_congr rfl
          intro i _
          exact mul_comm _ _
        _ = ∑ i : s, (∑ j, (M.entry i.val j : ℚ) * y j) * x i := by
          exact sum_mul_extendZero s x (fun i => ∑ j, (M.entry i j : ℚ) * y j)
        _ = _ := by
          apply Finset.sum_congr rfl
          intro i _
          have h : (∑ j, (M.entry i.val j : ℚ) * y j) =
              ∑ j : s, (M.entry i.val j.val : ℚ) * x j :=
            sum_mul_extendZero s x (fun j => (M.entry i.val j : ℚ))
          rw [h]
          exact mul_comm _ _
    rw [hq] at hneg
    exact hneg

@[simp] theorem principal_entry (M : Intersection ι) (s : Finset ι) (i j : s) :
    (M.principal s).entry i j = M.entry i.val j.val := rfl

@[simp] theorem principal_adjacent (M : Intersection ι) (s : Finset ι) (i j : s) :
    (M.principal s).Adjacent i j ↔ M.Adjacent i.val j.val := by
  constructor
  · intro h
    exact ⟨fun he => h.1 (Subtype.ext he), h.2⟩
  · intro h
    exact ⟨fun he => h.1 (congrArg Subtype.val he), h.2⟩

/-- The hereditary leaf property passes to the induced subgraph. -/
theorem principal_leafPeelable (M : Intersection ι) (s : Finset ι)
    (hforest : QHD.Algebra.LeafPeelable M.Adjacent) :
    QHD.Algebra.LeafPeelable (M.principal s).Adjacent := by
  classical
  intro t ht
  let u : Finset ι := t.image Subtype.val
  have hu : u.Nonempty := by
    obtain ⟨a,ha⟩ := ht
    exact ⟨a.val, Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
  obtain ⟨p,hp,hleaf⟩ := hforest u hu
  obtain ⟨a,ha,hap⟩ := Finset.mem_image.mp hp
  refine ⟨a,ha,?_⟩
  intro j hj l hl haj hal
  apply Subtype.ext
  have hj' : j.val ∈ u := Finset.mem_image.mpr ⟨j,hj,rfl⟩
  have hl' : l.val ∈ u := Finset.mem_image.mpr ⟨l,hl,rfl⟩
  have haj' := (M.principal_adjacent s a j).mp haj
  have hal' := (M.principal_adjacent s a l).mp hal
  rw [hap] at haj' hal'
  exact hleaf j.val hj' l.val hl' haj' hal'

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- The twisted system only on the chosen subset: no equations or
reciprocity conditions at exterior vertices are required. -/
theorem principal_twisted_kernel (M : Intersection ι) (s : Finset ι)
    (lam : ι → ι → K) (τ : ι → K)
    (diag : ∀ i ∈ s, lam i i = 1)
    (recip : ∀ i ∈ s, ∀ j ∈ s, M.Adjacent i j → lam i j * lam j i = 1)
    (forest : QHD.Algebra.LeafPeelable M.Adjacent)
    (hτ : ∀ i ∈ s, (∑ j ∈ s, (M.entry i j : K) * lam i j * τ j) = 0) :
    ∀ i ∈ s, τ i = 0 := by
  classical
  let A := M.principal s
  let L : s → s → K := fun i j => lam i.val j.val
  let T : s → K := fun i => τ i.val
  have hdiag : ∀ i, L i i = 1 := fun i => diag i.val i.property
  have hrecip : ∀ i j, A.Adjacent i j → L i j * L j i = 1 := by
    intro i j h
    exact recip i.val i.property j.val j.property ((M.principal_adjacent s i j).mp h)
  have hrow : ∀ i, A.twistedRow L T i = 0 := by
    intro i
    change (∑ j : s, (M.entry i.val j.val : K) * lam i.val j.val * τ j.val) = 0
    calc
      (∑ j : s, (M.entry i.val j.val : K) * lam i.val j.val * τ j.val) =
          ∑ j ∈ s, (M.entry i.val j : K) * lam i.val j * τ j :=
        Finset.sum_finset_coe (fun j => (M.entry i.val j : K) * lam i.val j * τ j) s
      _ = 0 := hτ i.val i.property
  have hh := A.twisted_forest_kernel L T hdiag hrecip (M.principal_leafPeelable s forest) hrow
  intro i hi
  exact hh ⟨i,hi⟩

end QHD.Numerical.Intersection

#print axioms QHD.Numerical.Intersection.principal
#print axioms QHD.Numerical.Intersection.principal_twisted_kernel
