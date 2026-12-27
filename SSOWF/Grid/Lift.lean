import SSOWF.Grid.Index

/-! Restrict a circuit to the old input prefix, then conjoin a spare selector.
A rule mentioning an input outside the old prefix was always false, so the compiler
removes it before the additional shares are made public. -/

namespace SSOWF.Grid
open MonotoneCircuit Turing.MultiTapeTM

def mask (m : ℕ) (x : Word) : Word :=
  (List.range m).map fun i => x.getD i false

def augment (m n : ℕ) (x : Word) : Word :=
  (List.range m).map fun i => if i < n then x.getD i false else true

@[fun_prop] theorem mask_time :
    ComputableInPolyTime (fun p : ℕ × Word => mask p.1 p.2) (encProd encUnary encBits) encBits := by
  polytime [mask]

@[fun_prop] theorem augment_time :
    ComputableInPolyTime (fun p : ℕ × ℕ × Word => augment p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encUnary encBits)) encBits := by
  polytime [augment]

@[simp] theorem mask_length (m : ℕ) (x : Word) : (mask m x).length = m := by simp [mask]

@[simp] theorem augment_length (m n : ℕ) (x : Word) : (augment m n x).length = m := by
  simp [augment]

theorem mask_getD (m : ℕ) (x : Word) {i : ℕ} (hi : i < m) :
    (mask m x).getD i false = x.getD i false := by
  rw [mask,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

theorem augment_getD (m n : ℕ) (x : Word) {i : ℕ} (hi : i < m) :
    (augment m n x).getD i false = if i < n then x.getD i false else true := by
  rw [augment,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map,List.getElem_range]

theorem coalition_exists (m : ℕ) (x : Word) (hx : x.length = m) :
    ∃ A : Finset (Fin m), x = coalitionBits A := by
  refine ⟨Finset.univ.filter fun i => x.getD i.val false,?_⟩
  unfold coalitionBits
  apply List.ext_getElem (by simp [hx])
  intro i hi hi'
  rw [List.getElem_ofFn]
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.getD_eq_getElem _ _ hi]
  simp

theorem mask_exists (m : ℕ) (x : Word) : ∃ A : Finset (Fin m), mask m x = coalitionBits A :=
  coalition_exists m _ (mask_length m x)

@[simp] theorem mask_coalition (m : ℕ) (A : Finset (Fin m)) :
    mask m (coalitionBits A) = coalitionBits A := by
  apply List.ext_getElem (by simp [coalitionBits])
  intro i hi hi'
  rw [← List.getD_eq_getElem _ false hi,mask_getD _ _ (by simpa using hi),
    List.getD_eq_getElem _ _ hi']

structure Lift (G : AccessFamily) where
  H : AccessFamily
  mp : IsMP H
  empty : ∀ m, ¬ H m ∅
  equiv : ∀ (m : ℕ), 0 < m → ∀ A : Finset (Fin (count m)),
    ∃ B : Finset (Fin m), coalitionBits B = augment m (count m) (coalitionBits A) ∧
      (H m B ↔ G (count m) A)

namespace Lift

def trim (n : ℕ) (L : Layer) : Layer :=
  L.filter fun r => r.2.1.all fun i => decide (i < n)

def compile (n : ℕ) (C : Code) : Code :=
  C.map (trim n) ++ [[(0,[n],[0])]]

theorem compile_time :
    ComputableInPolyTime (fun p : ℕ × Code => compile p.1 p.2)
      (encProd encUnary encCode) encCode := by
  polytime [compile,trim,encCode,encLayer,encRule]

variable {m n : ℕ} {x : Word}

theorem trim_step (hm : n ≤ m) (hx : x.length = n) (a : List ℕ) (L : Layer) :
    MonotoneCircuit.step (augment m n x) a (trim n L) = MonotoneCircuit.step x a L := by
  unfold MonotoneCircuit.step trim
  rw [List.filter_filter]
  apply congrArg (List.map Prod.fst)
  apply List.filter_congr
  intro r _
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h,hw⟩,hi⟩
    refine ⟨fun i hmem => ?_,hw⟩
    have he := h i hmem
    rw [augment_getD _ _ _ ((hi _ hmem).trans_le hm),ite_eq_left (hi i hmem)] at he
    exact he
  · rintro ⟨h,hw⟩
    have hi (i : ℕ) (hmem : i ∈ r.2.1) : i < n := by
      by_contra hn
      have he := h i hmem
      rw [List.getD_eq_default _ _ (by omega)] at he
      contradiction
    refine ⟨⟨fun i hmem => ?_,hw⟩,hi⟩
    rw [augment_getD _ _ _ ((hi _ hmem).trans_le hm),ite_eq_left (hi i hmem)]
    exact h _ hmem

theorem trim_run (hm : n ≤ m) (hx : x.length = n) (C : Code) :
    (C.map (trim n)).foldl (MonotoneCircuit.step (augment m n x)) [] =
      C.foldl (MonotoneCircuit.step x) [] := by
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C L ih =>
    simp only [List.map_append,List.map_singleton,List.foldl_append,List.foldl_cons,List.foldl_nil,
      ih,trim_step hm hx]

theorem eval_compile (n : ℕ) (C : Code) (x : Word) :
    eval (compile n C) x = true ↔ x.getD n false = true ∧ eval (C.map (trim n)) x = true := by
  simp [compile,mem_step,-List.getD_eq_getElem?_getD]

theorem augmented (hm : n < m) (hx : x.length = n) (C : Code) :
    eval (compile n C) (augment m n x) = true ↔ eval C x = true := by
  rw [eval_compile,augment_getD _ _ _ hm,ite_eq_right (lt_irrefl _),eval_true,
    trim_run hm.le hx,eval_true,eq_self,true_and]

theorem empty_rejected (m n : ℕ) (C : Code) :
    ¬ eval (compile n C) (coalitionBits (∅ : Finset (Fin m))) = true := by
  rw [eval_compile,coalitionBits_read]
  simp

end Lift

theorem ofMP {G : AccessFamily} (h : IsMP G) : Nonempty (Lift G) := by
  obtain ⟨gen,ht,he⟩ := h
  let gen' := fun m => Lift.compile (count m) (gen (count m))
  have hgen : ComputableInPolyTime gen' encUnary encCode :=
    Lift.compile_time.comp (count_time.prod (ht.comp count_time))
  refine ⟨⟨fun m B => eval (gen' m) (coalitionBits B) = true,
    ⟨_,hgen,fun _ _ => Iff.rfl⟩,fun m => Lift.empty_rejected m _ _,?_⟩⟩
  intro m hm A
  obtain ⟨B,hB⟩ := coalition_exists m (augment m (count m) (coalitionBits A)) (by simp)
  refine ⟨B,hB.symm,?_⟩
  rw [← hB]
  exact (Lift.augmented (count_lt hm) (by simp [coalitionBits]) _).trans (he _ _)

end SSOWF.Grid
