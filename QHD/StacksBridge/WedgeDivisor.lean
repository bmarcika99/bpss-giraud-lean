import QHD.StacksBridge.WedgeDescent

/-! # The exceptional divisor of a pulled-back exact two-form

The same effective integral cycle cuts out the evaluation image on
both affine opens. Its ideal line is the dual of the canonical line.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Wedge
open QHD.Numerical QHD.Log CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {M : Intersection ι}
    {K A : Type u} [Field K] [CharZero K] [CommRing A] [Algebra K A]
    {X : Scheme.{u}} {f : X ⟶ Spec (.of A)}
    {C : ι → EmbeddedLine (algebraMap K A) f}
    {E : ι → X.IdealSheafData} {V : Cover X} {J : X.Modules}
    [IsLocalRing A] [IsProper f] [IsIntegral X] [IsLocallyNoetherian X]
    [(structureModule X).IsCoherent]
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u,u,u}
      (resolutionOver (algebraMap K A) f).relativeDifferentials 2]

/-- On the two covering affines the zero ideal of the wedge is exactly
the ideal of T. The equivalence of the two line bundles is obtained by
descending the evaluation maps into that ideal. -/
theorem divisor {D : TangentCharts C E M V} (snc : D.transverse) (i : ι)
    (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (a : InvertibleLine (line K f)) (j : InvertibleLine J)
    (e : Reduced.tensor J (line K f) ≅ structureModule X)
    {x y : A} (gen : Submodule.span A
      ({KaehlerDifferential.D K A x,KaehlerDifferential.D K A y} :
        Set (KaehlerDifferential K A)) = ⊤) :
    ∃ T : ICycle ι, 0 ≤ T ∧
      (∀ z, (∃ t, contraction a e x y V.U t = z) ↔
        z ∈ (integralCycleIdeal E T).ideal (firstOpen V)) ∧
      (∀ z, (∃ t, contraction a e x y V.V t = z) ↔
        z ∈ (integralCycleIdeal E T).ideal (secondOpen V)) ∧
      Nonempty (J ≅ twisted E (structureModule X) T) := by
  letI := Pluri.qc j
  letI := Pluri.qc (Pluri.unit_inv X)
  letI : Nonempty V.U := ⟨⟨center D i,(first_centers D).mem i⟩⟩
  letI : Nonempty V.V := ⟨⟨center D i,(second_centers D).mem i⟩⟩
  letI : Nonempty V.over := ⟨centerPoint D i⟩
  let P := firstOpen V
  let Q := secondOpen V
  let O := commonOpen f V
  let q := contraction a e x y
  let G : ∀ k, ComponentEquation E k O := fun k => (D.onV k).restrictTo (V := O) V.r
  obtain ⟨iu,T,ht,hu⟩ := chart_image (P := P) snc r iso a e gen (first_centers D) V.l D.onU
  obtain ⟨iv,S,hs,hv⟩ := chart_image (P := Q) snc r iso a e gen (second_centers D) V.r D.onV
  have io := (chart_image (P := O) snc r iso a e gen (common_centers D) le_rfl G).1
  let I := integralCycleIdeal E T
  have ho := image_restrict (P := P) (Q := O) (J := J) (I := I) V.l
    (q V.U) (q V.over) (contraction_res a e x y V.l) iu hu
  have ho' := image_restrict (P := Q) (Q := O) (J := J) (I := integralCycleIdeal E S) V.r
    (q V.V) (q V.over) (contraction_res a e x y V.r) iv hv
  have nz (k : ι) : X.presheaf.map (homOfLE V.r).op (D.onV k).x ≠ 0 := by
    letI : Algebra K X.functionField := fieldAlgebra (algebraMap K A) f
    obtain ⟨_,_,u,_,_,he⟩ := equation_ratios D
      (fieldAlgebra_coefficients (algebraMap K A) f) (U := O) le_rfl G k k
    intro hz
    change (G k).x = 0 at hz
    apply parameter_ne D snc k
    rw [he,hz,map_zero,mul_zero]
  have detect (B : ICycle ι) (hb : 0 ≤ B) (z : Γ(X,V.V)) :=
    cycle_mem_restrict (P := Q) (Q := O) V.r (second_centers D) (common_centers D)
      D.onV nz B hb z
  have hv' (z : Γ(X,V.V)) : (∃ s, q V.V s = z) ↔ z ∈ I.ideal Q :=
    (hv z).trans ((detect S hs z).symm.trans
      ((ho' _).symm.trans ((ho _).trans (detect T ht z))))
  refine ⟨T,ht,hu,hv',?_⟩
  letI := Pluri.ideal_qc I
  obtain ⟨u,eu⟩ := image_equiv (J := J) (P := P) (I := I) (q V.U) iu hu
  obtain ⟨v,ev⟩ := image_equiv (J := J) (P := Q) (I := I) (q V.V) iv hv'
  obtain ⟨w,ew⟩ := image_equiv (J := J) (P := O) (I := I) (q V.over) io ho
  have inj : Function.Injective (inclusion I O) := inj_app (cycleTwistι I (structureModule X)) V.over
  refine V.descend_iso (F := J) (G := Pluri.idealLine I) (V.affine_intersection f)
    u v w ?_ ?_
  · intro s
    apply inj
    rw [inclusion_res (P := P) (Q := O),eu,ew]
    exact (contraction_res a e x y V.l s).symm
  · intro s
    apply inj
    rw [inclusion_res (P := Q) (Q := O),ev,ew]
    exact (contraction_res a e x y V.r s).symm

/-- The canonical class itself, with no multiple, is the class of the
effective exceptional cycle of the wedge. -/
theorem canonical_class {D : TangentCharts C E M V} (snc : D.transverse) (i : ι)
    (r : ExceptionalFamily f E) (iso : IsIso (f ∣_ puncturedSpectrum A))
    (a : InvertibleLine (line K f))
    {x y : A} (gen : Submodule.span A
      ({KaehlerDifferential.D K A x,KaehlerDifferential.D K A y} :
        Set (KaehlerDifferential K A)) = ⊤) :
    ∃ T : ICycle ι, 0 ≤ T ∧ X.picardClass _ a = D.divisors.cycleClass T := by
  letI : AddCommGroup X.picardGroup :=
    Stacks.SheafOfModules.instAddCommGroupPicardGroup X.presheaf X.ringCatIsSheaf
  obtain ⟨J,j,hj,⟨e⟩⟩ := Pluri.dual_exists a
  obtain ⟨T,ht,_,_,he⟩ := divisor snc i r iso a j e gen
  obtain ⟨b,hb⟩ := Pluri.ideal_class D.divisors T ht
  have eq := (X.picardClass_eq_iff _ _ j b).mpr he
  rw [hj,hb] at eq
  exact ⟨T,ht,neg_injective eq⟩

end QHD.StacksBridge.OpenCech.Wedge
