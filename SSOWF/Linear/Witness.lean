import SSOWF.Linear.Schedule

/-! One extra layer adds two alternatives. The first requires the penultimate bit and
the smaller separator. The second requires every bit except the penultimate one. -/

namespace SSOWF.Linear
open MonotoneCircuit Turing.MultiTapeTM

variable {m n : ℕ}

def Reads (m : ℕ) (C : Code) : Prop :=
  ∀ L ∈ C, ∀ r ∈ L, ∀ i ∈ r.2.1, i < m

theorem reads_inner (hm : 0 < m) : Reads m (Separator.generate m) := by
  unfold Separator.generate
  split
  · next h =>
    rw [Separator.load_eq h]
    let a := Secrets.aOf m
    let k := Secrets.kOf m
    have V := Separator.validTable a k
    have H := Separator.compactTable a k
    intro L hL r hr i hi
    obtain ⟨_,rfl⟩ := List.mem_replicate.mp hL
    obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
    obtain rfl := List.mem_singleton.mp hi
    exact (Separator.pack_lt (V.bounds e he).1 ((H.bound e he).2.2 o ho).1).trans_le
      (Separator.fits h)
  · simpa [Reads] using hm

theorem Reads.eval_eq {C : Code} (h : Reads m C) {x y : List Bool}
    (hx : ∀ i < m, x.getD i false = y.getD i false) : eval C x = eval C y := by
  suffices C.foldl (step x) [] = C.foldl (step y) [] by rw [eval,eval,this]
  induction C using List.reverseRecOn with
  | nil => rfl
  | append_singleton C L ih =>
    have hC : Reads m C := fun l hl => h l (List.mem_append_left _ hl)
    have hL := h L (by simp)
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,ih hC,MonotoneCircuit.step]
    apply congrArg (List.map Prod.fst)
    apply List.filter_congr
    intro r hr
    have he : (r.2.1.all fun i => x.getD i false) = (r.2.1.all fun i => y.getD i false) := by
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      exact forall_congr' fun i => forall_congr' fun hi => by rw [hx i (hL _ hr _ hi)]
    rw [he]

def selector (hn : 4 ≤ n) : Fin n := ⟨n-2,by omega⟩
def guard (hn : 4 ≤ n) : Fin n := ⟨n-1,by omega⟩
def emb (hn : 4 ≤ n) : Fin (size n) ↪ Fin n := Fin.castLEEmb ((room hn).trans (Nat.sub_le _ _))

theorem guard_ne (hn : 4 ≤ n) : guard hn ≠ selector hn := by
  intro h
  have h' : n-1 = n-2 := congrArg Fin.val h
  omega

theorem emb_lt (hn : 4 ≤ n) (i : Fin (size n)) : (emb hn i).val < n-2 :=
  i.isLt.trans_le (room hn)

theorem emb_ne (hn : 4 ≤ n) (i : Fin (size n)) : emb hn i ≠ selector hn :=
  fun h => (emb_lt hn i).ne (congrArg Fin.val h)

/-- The last layer lists every input other than the selector in its second rule. -/
def finalLayer (n : ℕ) : Layer :=
  [(0,[n-2],[0]),(0,(n-1)::List.range (n-2),[])]

def generate (n : ℕ) : Code :=
  if 4 ≤ n then Separator.generate (size n) ++ [finalLayer n]
  else if n = 0 then [] else [[(0,List.range n,[])]]

def witness (n : ℕ) (A : Finset (Fin n)) := eval (generate n) (coalitionBits A) = true

theorem generate_time : ComputableInPolyTime generate encUnary encCode := by
  have h : ComputableInPolyTime (fun n => Separator.generate (size n)) encUnary encCode :=
    Separator.generate_time.comp size_time
  polytime [generate,finalLayer,encCode,encLayer,encRule]

theorem witness_isMP : IsMP witness := ⟨generate,generate_time,fun _ _ => Iff.rfl⟩

private theorem rest_inputs (hn : 4 ≤ n) (A : Finset (Fin n)) :
    (∀ i ∈ (n-1)::List.range (n-2), (coalitionBits A).getD i false = true) ↔
      ∀ i : Fin n, i ≠ selector hn → i ∈ A := by
  constructor
  · intro h i hi
    have hne : i.val ≠ n-2 := fun e => hi (Fin.ext e)
    apply (coalitionBits_fin A i).mp
    apply h
    rw [List.mem_cons,List.mem_range]
    omega
  · intro h j hj
    rw [List.mem_cons,List.mem_range] at hj
    let i : Fin n := ⟨j,by omega⟩
    exact (coalitionBits_fin A i).mpr (h i (by
      intro e
      have : j = n-2 := congrArg Fin.val e
      omega))

theorem formula (hn : 4 ≤ n) (A : Finset (Fin n)) :
    witness n A ↔
      (selector hn ∈ A ∧ eval (Separator.generate (size n)) (coalitionBits A) = true) ∨
      ∀ i : Fin n, i ≠ selector hn → i ∈ A := by
  rw [witness,generate,ite_eq_left hn,eval_true,List.foldl_append,List.foldl_cons,
    List.foldl_nil,mem_step,finalLayer,eval_true,← rest_inputs hn]
  have he : (coalitionBits A).getD (n-2) false = true ↔ selector hn ∈ A :=
    coalitionBits_fin A (selector hn)
  simp [he,-List.getD_eq_getElem?_getD]

theorem small (hn : n < 4) (hp : 0 < n) (A : Finset (Fin n)) :
    witness n A ↔ ∀ i, i ∈ A := by
  rw [witness,generate,ite_eq_right (not_le.mpr hn),ite_eq_right hp.ne']
  simp [mem_step,-List.getD_eq_getElem?_getD]
  constructor
  · intro h i
    exact (coalitionBits_fin A i).mp (h _ i.isLt)
  · intro h j hj
    exact (coalitionBits_fin A ⟨j,hj⟩).mpr (h _)

end SSOWF.Linear
