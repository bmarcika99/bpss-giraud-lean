import QHD.StacksBridge.NormalQuasicoherence

/-! # Sections of the actual finite sum of normal lines

Encode the tuple in the iterated binary biproduct used by normalList.
The induction keeps all indices, including the ones outside the list,
so the restriction formula does not depend on reindexing an open.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped ModuleCat.Algebra

universe u v

namespace QHD.StacksBridge.OpenCech
open QHD.Numerical

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] normalSum_qc

variable {ι : Type v} [Fintype ι] [DecidableEq ι]
    {K A : Type u} [Field K] [CommRing A] {X : Scheme.{u}}
    {ρ : K →+* A} {f : X ⟶ Spec (.of A)}

namespace NormalAssembly
open scoped ZeroObject

section Binary

variable {F G : X.Modules} {W W' : X.Opens}

def joinSections (x : Γ(F,W)) (y : Γ(G,W)) : Γ(F ⊞ G,W) :=
  (biprod.inl : F ⟶ F ⊞ G).app W x + (biprod.inr : G ⟶ F ⊞ G).app W y

theorem join_zero (x : Γ(F,W)) (y : Γ(G,W)) :
    joinSections x y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    have a := congrArg ((biprod.fst : F ⊞ G ⟶ F).app W) h
    have b := congrArg ((biprod.snd : F ⊞ G ⟶ G).app W) h
    rw [joinSections,map_add,map_zero,← comp_apply,← comp_apply,biprod.inl_fst,
      biprod.inr_fst] at a
    rw [joinSections,map_add,map_zero,← comp_apply,← comp_apply,biprod.inl_snd,
      biprod.inr_snd] at b
    change x + 0 = 0 at a
    change 0 + y = 0 at b
    exact ⟨(add_zero x).symm.trans a,(zero_add y).symm.trans b⟩
  · rintro ⟨rfl,rfl⟩
    rw [joinSections,map_zero,map_zero,add_zero]

theorem join_total (s : Γ(F ⊞ G,W)) :
    joinSections ((biprod.fst : F ⊞ G ⟶ F).app W s) ((biprod.snd : F ⊞ G ⟶ G).app W s) = s :=
  congrArg (fun m : (F ⊞ G) ⟶ (F ⊞ G) => m.app W s) (biprod.total (X := F) (Y := G))

theorem join_res (h : W' ≤ W) (x : Γ(F,W)) (y : Γ(G,W)) :
    res (F ⊞ G) h (joinSections x y) = joinSections (res F h x) (res G h y) := by
  unfold joinSections
  rw [map_add,app_res,app_res]

theorem zero_section (x : Γ((0 : X.Modules),W)) : x = 0 :=
  congrArg (fun m : (0 : X.Modules) ⟶ (0 : X.Modules) => m.app W x)
    ((isZero_zero X.Modules).eq_of_tgt (𝟙 _) 0)

end Binary

abbrev Tuple (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) (W : X.Opens) :=
  ∀ i, Γ((Y i).push (M.entry i i),W)

variable (Y : ι → EmbeddedLine ρ f) (M : Intersection ι) (W : X.Opens)

def assemble : (l : List ι) → Tuple Y M W →ₗ[Γ(X,W)] Γ(normalList Y M l,W)
  | [] => 0
  | i :: l =>
    { toFun := fun s => joinSections (s i) (assemble l s)
      map_add' := by
        intro s t
        change joinSections (s i + t i) (assemble l (s + t)) =
          joinSections (s i) (assemble l s) + joinSections (t i) (assemble l t)
        rw [map_add]
        unfold joinSections
        rw [map_add,map_add,add_add_add_comm]
      map_smul' := by
        intro c s
        change joinSections (c • s i) (assemble l (c • s)) =
          c • joinSections (s i) (assemble l s)
        rw [map_smul]
        unfold joinSections
        rw [Scheme.Modules.Hom.app_smul,Scheme.Modules.Hom.app_smul,smul_add] }

theorem cons (i : ι) (l : List ι) (s : Tuple Y M W) :
    assemble Y M W (i :: l) s = joinSections (s i) (assemble Y M W l s) := by
  rw [assemble] <;> rfl

theorem zero_iff (l : List ι) (s : Tuple Y M W) :
    assemble Y M W l s = 0 ↔ ∀ i ∈ l, s i = 0 := by
  induction l with
  | nil => simp [assemble]
  | cons i l ih =>
    change joinSections (s i) (assemble Y M W l s) =
      (0 : Γ((Y i).push (M.entry i i) ⊞ normalList Y M l,W)) ↔
        ∀ j ∈ i :: l, s j = 0
    refine (join_zero (F := (Y i).push (M.entry i i))
      (G := normalList Y M l) (s i) (assemble Y M W l s)).trans ?_
    constructor
    · rintro ⟨hi,hl⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact hi
      · exact (ih.mp hl) j hj
    · intro h
      exact ⟨h i List.mem_cons_self, ih.mpr (fun j hj => h j (List.mem_cons_of_mem _ hj))⟩

theorem onto (l : List ι) (hl : l.Nodup) : Function.Surjective (assemble Y M W l) := by
  induction l with
  | nil =>
    intro x
    refine ⟨0,?_⟩
    rw [map_zero]
    exact (zero_section (X := X) (W := W) x).symm
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    intro x
    let F := (Y i).push (M.entry i i)
    let G := normalList Y M l
    change Γ(F ⊞ G,W) at x
    let u := (biprod.fst : F ⊞ G ⟶ F).app W x
    let v := (biprod.snd : F ⊞ G ⟶ G).app W x
    obtain ⟨t,ht⟩ := ih hl v
    let s : Tuple Y M W := Function.update t i u
    have es : s i = u := Function.update_self _ _ _
    have rest : assemble Y M W l s = assemble Y M W l t := by
      rw [← sub_eq_zero,← map_sub,zero_iff]
      intro k hk
      have ne : k ≠ i := fun e => hi (e ▸ hk)
      change s k - t k = 0
      rw [show s k = t k from Function.update_of_ne ne _ _,sub_self]
    refine ⟨s,?_⟩
    rw [cons,es,rest,ht]
    exact join_total (F := F) (G := G) x

theorem natural {W' : X.Opens} (h : W' ≤ W) (l : List ι)
    (s : Tuple Y M W) (t : Tuple Y M W')
    (e : ∀ i, res ((Y i).push (M.entry i i)) h (s i) = t i) :
    res (normalList Y M l) h (assemble Y M W l s) = assemble Y M W' l t := by
  induction l with
  | nil => simp [assemble]
  | cons i l ih =>
    rw [cons,cons]
    refine (join_res (F := (Y i).push (M.entry i i)) (G := normalList Y M l)
      h (s i) (assemble Y M W l s)).trans ?_
    rw [e i,ih]

abbrev indices (ι : Type v) [Fintype ι] := (Finset.univ : Finset ι).toList

def pack : Tuple Y M W →ₗ[Γ(X,W)] Γ(normalSum Y M,W) :=
  assemble Y M W (indices ι)

theorem pack_onto : Function.Surjective (pack Y M W) :=
  onto Y M W _ (Finset.nodup_toList _)

theorem pack_zero (s : Tuple Y M W) : pack Y M W s = 0 ↔ ∀ i, s i = 0 := by
  rw [pack,zero_iff]
  simp [indices]

end NormalAssembly
end QHD.StacksBridge.OpenCech

#print axioms QHD.StacksBridge.OpenCech.NormalAssembly.pack_onto
#print axioms QHD.StacksBridge.OpenCech.NormalAssembly.pack_zero
#print axioms QHD.StacksBridge.OpenCech.NormalAssembly.natural
