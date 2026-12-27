import SSOWF.Shallow.Core

/-! The last layer is the one used by the linear witness. Closing its selector makes
the two circuits identical. With the selector open and guard absent, the new circuit
reads only the shortened separator. -/

namespace SSOWF.Shallow
open MonotoneCircuit Turing.MultiTapeTM
open Linear (selector guard emb guard_ne emb_ne guard_out finalLayer)

def generate (g : ℕ → ℕ) (n : ℕ) : Code :=
  if 4 ≤ n then core g n ++ [finalLayer n] else Linear.generate n

def witness (g : ℕ → ℕ) (n : ℕ) (A : Finset (Fin n)) :=
  eval (generate g n) (coalitionBits A) = true

variable {g : ℕ → ℕ} {n : ℕ}

theorem generate_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (generate g) encUnary encCode := by
  have := core_time hg
  have := Linear.generate_time
  polytime [generate,finalLayer,encCode,encLayer,encRule]

theorem witness_isMP (hg : ComputableInPolyTime g encUnary encNat) :
    IsMP (witness g) := ⟨_,generate_time hg,fun _ _ => Iff.rfl⟩

theorem layers (g : ℕ → ℕ) (n : ℕ) : (generate g n).length ≤ g n + 3 := by
  by_cases hn : 4 ≤ n
  · rw [generate,ite_eq_left hn,List.length_append,List.length_singleton]
    exact Nat.succ_le_succ (core_length g n)
  · rw [generate,ite_eq_right hn,Linear.generate,ite_eq_right hn]
    split <;> simp

theorem reads (g : ℕ → ℕ) (n : ℕ) : Linear.Reads n (generate g n) := by
  by_cases hn : 4 ≤ n
  · intro L hL
    rw [generate,ite_eq_left hn] at hL
    rcases List.mem_append.mp hL with h|h
    · exact fun r hr i hi => (core_reads g n L h r hr i hi).trans_le
        ((Linear.room hn).trans (Nat.sub_le ..))
    · exact Linear.reads n L (by rw [Linear.generate,ite_eq_left hn]; exact List.mem_append_right _ h)
  · rw [generate,ite_eq_right hn]
    exact Linear.reads n

private theorem last_layer (hn : 4 ≤ n) (A : Finset (Fin n)) (C : Code) :
    eval (C ++ [finalLayer n]) (coalitionBits A) = true ↔
      (selector hn ∈ A ∧ eval C (coalitionBits A) = true) ∨
      (guard hn ∈ A ∧ ∀ j < n-2, (coalitionBits A).getD j false = true) := by
  have hu : (coalitionBits A).getD (n-2) false = true ↔ selector hn ∈ A :=
    coalitionBits_fin A (selector hn)
  have hv : (coalitionBits A).getD (n-1) false = true ↔ guard hn ∈ A :=
    coalitionBits_fin A (guard hn)
  rw [eval_true,List.foldl_append,List.foldl_cons,List.foldl_nil,mem_step,finalLayer,eval_true]
  simp [hu,hv,-List.getD_eq_getElem?_getD]

theorem closed (g : ℕ → ℕ) (hn : 4 ≤ n) (A : Finset (Fin n)) (hu : selector hn ∉ A) :
    witness g n A ↔ ∀ i : Fin n, i ≠ selector hn → i ∈ A := by
  have he : witness g n A ↔ Linear.witness n A := by
    rw [witness,generate,Linear.witness,Linear.generate,ite_eq_left hn,ite_eq_left hn,
      last_layer hn,last_layer hn]
    simp [hu]
  rw [he,Linear.formula hn]
  simp [hu]

theorem lifted_iff (g : ℕ → ℕ) (hn : 4 ≤ n) (A : Finset (Fin (Linear.size n))) :
    witness g n (A.map (emb hn) ∪ {selector hn}) ↔ eval (core g n) (coalitionBits A) = true := by
  have hv : guard hn ∉ A.map (emb hn) ∪ {selector hn} := by
    simp [guard_out hn A,guard_ne hn]
  rw [witness,generate,ite_eq_left hn,last_layer hn]
  have he := (core_reads g n).eval_eq (x := coalitionBits (A.map (emb hn) ∪ {selector hn}))
    (y := coalitionBits A) (by
      intro j hj
      let i : Fin (Linear.size n) := ⟨j,hj⟩
      rw [Bool.eq_iff_iff]
      change (coalitionBits _).getD (emb hn i).val false = true ↔
        (coalitionBits A).getD i.val false = true
      rw [coalitionBits_fin,coalitionBits_fin,Finset.mem_union,Finset.mem_singleton,
        Finset.mem_map',or_iff_left (emb_ne hn i)])
  have hu : selector hn ∈ A.map (emb hn) ∪ {selector hn} := by simp
  simp only [he,hv,hu,false_and,or_false,true_and]

theorem relevant (g : ℕ → ℕ) (n : ℕ) (i : Fin n) :
    ∃ A : Finset (Fin n), i ∉ A ∧ ¬ witness g n A ∧ witness g n (insert i A) := by
  by_cases hn : 4 ≤ n
  · by_cases hi : i = selector hn
    · subst i
      let P := innerPos g n (fun _ => false)
      have hu : selector hn ∉ P.map (emb hn) := by
        rintro h
        obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
        exact emb_ne hn j e
      refine ⟨_,hu,?_,?_⟩
      · exact fun h => guard_out hn P ((closed g hn _ hu).mp h _ (guard_ne hn))
      · rw [← Finset.singleton_union,Finset.union_comm,lifted_iff]
        exact (core_separates _ _ _).1
    · let U := Finset.univ.erase (selector hn)
      have hu (j : Fin n) (hj : j ≠ selector hn) : j ∈ U := by simp [U,hj]
      have hsel : selector hn ∉ U := Finset.notMem_erase _ _
      refine ⟨U.erase i,Finset.notMem_erase _ _,?_,?_⟩
      · rw [closed g hn _ (fun h => hsel (Finset.mem_of_mem_erase h))]
        exact fun h => Finset.notMem_erase _ _ (h i hi)
      · rw [Finset.insert_erase (hu i hi),closed g hn _ hsel]
        exact hu
  · simpa only [witness,generate,ite_eq_right hn,Linear.witness] using Linear.relevant n i

end SSOWF.Shallow
