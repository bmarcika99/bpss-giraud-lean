import QHD.StacksBridge.PuncturedWedge

/-! # Descent of the image of the wedge

An image computation on a large affine persists on the intersection.
Conversely, membership in a product of the component ideals can be
tested there, since all component generic points survive restriction.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Stacks.Algebraization
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech.Wedge
open QHD.Numerical QHD.Geometry QHD.Log CodimOne

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000

variable {X : Scheme.{u}} {J L : X.Modules} {P Q : X.affineOpens}
    {I : X.IdealSheafData}

abbrev inclusion (I : X.IdealSheafData) (P : X.affineOpens) :
    Γ(Pluri.idealLine I,P.val) →ₗ[Γ(X,P.val)] Γ(X,P.val) :=
  ExactSections.onRing (cycleTwistι I (structureModule X)) P.val

theorem inclusion_image (I : X.IdealSheafData) (P : X.affineOpens) (z : Γ(X,P.val)) :
    (∃ t, inclusion I P t = z) ↔ z ∈ I.ideal P := by
  rw [← idealModule_obj_affine]
  constructor
  · rintro ⟨t,rfl⟩
    exact t.property
  · intro h
    exact ⟨⟨z,h⟩,rfl⟩

theorem inclusion_res (I : X.IdealSheafData) (l : Q.val ≤ P.val)
    (s : Γ(Pluri.idealLine I,P.val)) :
    inclusion I Q (res (Pluri.idealLine I) l s) =
      X.presheaf.map (homOfLE l).op (inclusion I P s) :=
  app_res (cycleTwistι I (structureModule X)) l s

/-- Identify a module of sections with the ideal using the given map. -/
theorem image_equiv (q : Γ(J,P.val) →ₗ[Γ(X,P.val)] Γ(X,P.val))
    (inj : Function.Injective q) (im : ∀ z, (∃ t, q t = z) ↔ z ∈ I.ideal P) :
    ∃ e : Γ(J,P.val) ≃ₗ[Γ(X,P.val)] Γ(Pluri.idealLine I,P.val),
      ∀ t, inclusion I P (e t) = q t := by
  have mi : Function.Injective (inclusion I P) := inj_app (cycleTwistι I (structureModule X)) P.val
  have lift (t : Γ(J,P.val)) : ∃ s, inclusion I P s = q t :=
    (inclusion_image I P _).mpr ((im _).mp ⟨t,rfl⟩)
  choose b hb using lift
  let d : Γ(J,P.val) →ₗ[Γ(X,P.val)] Γ(Pluri.idealLine I,P.val) :=
    { toFun := b
      map_add' := by intro x y; apply mi; rw [map_add,hb,hb,hb,map_add]
      map_smul' := by
        intro c x
        apply mi
        change inclusion I P (b (c • x)) = inclusion I P (c • b x)
        rw [map_smul,hb,hb,map_smul] }
  have bij : Function.Bijective d := by
    constructor
    · intro s t e
      exact inj ((hb s).symm.trans ((congrArg (inclusion I P) e).trans (hb t)))
    · intro s
      obtain ⟨t,ht⟩ := (im _).mpr ((inclusion_image I P _).mp ⟨s,rfl⟩)
      exact ⟨t,mi ((hb t).trans ht)⟩
  exact ⟨LinearEquiv.ofBijective d bij,hb⟩

theorem extend_linear [J.IsQuasicoherent] (l : Q.val ≤ P.val)
    (m : Γ(J,P.val) →ₗ[Γ(X,P.val)] Γ(L,P.val)) :
    ∃ a : Γ(J,Q.val) →ₗ[Γ(X,Q.val)] Γ(L,Q.val),
      ∀ s, a (res J l s) = res L l (m s) := by
  obtain ⟨b,hb⟩ := OpenAction.extend (F := J) (G := L) P.property m
  refine ⟨{ toFun := b.app Q.val l
            map_add' := map_add (b.app Q.val l).hom
            map_smul' := fun c s => b.linear Q.val l c s },?_⟩
  intro s
  exact (b.natural le_rfl l s).trans (congrArg (res L l) (hb s))

variable [J.IsQuasicoherent] [(structureModule X).IsQuasicoherent]

theorem image_restrict (l : Q.val ≤ P.val)
    (q : Γ(J,P.val) →ₗ[Γ(X,P.val)] Γ(X,P.val))
    (w : Γ(J,Q.val) →ₗ[Γ(X,Q.val)] Γ(X,Q.val))
    (nat : ∀ s, w (res J l s) = X.presheaf.map (homOfLE l).op (q s))
    (inj : Function.Injective q) (im : ∀ z, (∃ t, q t = z) ↔ z ∈ I.ideal P) :
    ∀ z, (∃ t, w t = z) ↔ z ∈ I.ideal Q := by
  letI := Pluri.ideal_qc I
  obtain ⟨e,he⟩ := image_equiv (I := I) (P := P) (J := J) q inj im
  obtain ⟨a,ha⟩ := extend_linear (P := P) (Q := Q) (J := J) (L := Pluri.idealLine I)
    l e.toLinearMap
  obtain ⟨b,hb⟩ := extend_linear (P := P) (Q := Q) (J := Pluri.idealLine I) (L := J)
    l e.symm.toLinearMap
  have left : (inclusion I Q).comp a = w := by
    apply Pluri.hom_ext_res (J := J) (G := structureModule X) (U := P) (W := Q) l
    intro s
    change inclusion I Q (a (res J l s)) = w (res J l s)
    calc
      _ = inclusion I Q (res (Pluri.idealLine I) l (e s)) :=
        congrArg (inclusion I Q) (ha s)
      _ = X.presheaf.map (homOfLE l).op (inclusion I P (e s)) :=
        inclusion_res (P := P) (Q := Q) I l (e s)
      _ = X.presheaf.map (homOfLE l).op (q s) :=
        congrArg (X.presheaf.map (homOfLE l).op) (he s)
      _ = _ := (nat s).symm
  have right : w.comp b = inclusion I Q := by
    apply Pluri.hom_ext_res (J := Pluri.idealLine I) (G := structureModule X)
      (U := P) (W := Q) l
    intro s
    change w (b (res (Pluri.idealLine I) l s)) =
      inclusion I Q (res (Pluri.idealLine I) l s)
    have h : q (e.symm s) = inclusion I P s :=
      (he (e.symm s)).symm.trans (congrArg (inclusion I P) (e.apply_symm_apply s))
    calc
      _ = w (res J l (e.symm s)) := congrArg w (hb s)
      _ = X.presheaf.map (homOfLE l).op (q (e.symm s)) := nat (e.symm s)
      _ = X.presheaf.map (homOfLE l).op (inclusion I P s) :=
        congrArg (X.presheaf.map (homOfLE l).op) h
      _ = _ := (inclusion_res (P := P) (Q := Q) I l s).symm
  intro z
  rw [← inclusion_image]
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨a s,LinearMap.congr_fun left s⟩
  · rintro ⟨s,rfl⟩
    exact ⟨b s,LinearMap.congr_fun right s⟩

variable {ι : Type v} [Fintype ι] [DecidableEq ι] {E : ι → X.IdealSheafData}
    {c : ι → X}

/-- At each step the generic point detects one prime factor. Cancellation
on the smaller affine permits the same test for arbitrary multiplicity. -/
theorem cycle_mem_restrict [IsDomain Γ(X,Q.val)] (l : Q.val ≤ P.val)
    (cp : Centers E c P) (cq : Centers E c Q) (G : ∀ i, ComponentEquation E i P)
    (nz : ∀ i, X.presheaf.map (homOfLE l).op (G i).x ≠ 0)
    (T : ICycle ι) (ht : 0 ≤ T) (z : Γ(X,P.val)) :
    X.presheaf.map (homOfLE l).op z ∈ (integralCycleIdeal E T).ideal Q ↔
      z ∈ (integralCycleIdeal E T).ideal P := by
  let φ := (X.presheaf.map (homOfLE l).op).hom
  let H := fun i => (G i).restrictTo (V := Q) l
  let g := fun i => (G i).x
  let h := fun i => (H i).x
  have one (i : ι) (t : Γ(X,P.val)) : h i ∣ φ t ↔ g i ∣ t := by
    change (H i).x ∣ φ t ↔ (G i).x ∣ t
    rw [← (H i).ideal,← (G i).ideal,← cq.prime i,← cp.prime i]
    apply not_iff_not.mp
    change X.presheaf.map (homOfLE l).op t ∉
        (Q.property.primeIdealOf ⟨c i,cq.mem i⟩).asIdeal ↔
      t ∉ (P.property.primeIdealOf ⟨c i,cp.mem i⟩).asIdeal
    rw [← Q.property.mem_basicOpen_iff_notMem_primeIdealOf,
      ← P.property.mem_basicOpen_iff_notMem_primeIdealOf,X.basicOpen_res]
    exact ⟨fun hz => hz.2,fun hz => ⟨cq.mem i,hz⟩⟩
  have reflect : ∀ t : Γ(X,P.val), equationProduct h T ∣ φ t ↔ equationProduct g T ∣ t := by
    refine induction_by_bumps (fun B => ∀ t : Γ(X,P.val),
      equationProduct h B ∣ φ t ↔ equationProduct g B ∣ t) ?_ ?_ T ht
    · intro t
      simp [equationProduct]
    · intro B i hb ih t
      rw [AffineRingData.product_step h B i hb,AffineRingData.product_step g B i hb]
      constructor
      · rintro ⟨s,hs⟩
        obtain ⟨d,hd⟩ := (one i t).mp ⟨equationProduct h B * s,by rw [hs,mul_assoc]⟩
        have eq : φ d = equationProduct h B * s := by
          rw [hd,map_mul,mul_assoc] at hs
          exact mul_left_cancel₀ (nz i) hs
        obtain ⟨b,he⟩ := (ih d).mp ⟨s,eq⟩
        exact ⟨b,by rw [hd,he,mul_assoc]⟩
      · rintro ⟨d,rfl⟩
        obtain ⟨s,hs⟩ := (ih (equationProduct g B * d)).mpr (dvd_mul_right _ _)
        refine ⟨s,?_⟩
        rw [mul_assoc,map_mul,hs,mul_assoc] <;> rfl
  rw [Pluri.principal H T ht,Pluri.principal G T ht,Ideal.mem_span_singleton,
    Ideal.mem_span_singleton]
  exact reflect z

end QHD.StacksBridge.OpenCech.Wedge
