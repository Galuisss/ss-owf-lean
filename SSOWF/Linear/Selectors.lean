import SSOWF.Linear.Witness

/-! The original samples leave the guard unset. Opening the selector then gives the
smaller witness exactly, whereas closing it exposes a conjunction of all remaining inputs. -/

namespace SSOWF.Linear
open MonotoneCircuit

variable {n : ℕ}

theorem reads (n : ℕ) : Reads n (generate n) := by
  intro L hL r hr j hj
  unfold generate at hL
  split at hL
  · next hn =>
    rcases List.mem_append.mp hL with hL|hL
    · exact (reads_inner (size_pos n) L hL r hr j hj).trans_le
        ((room hn).trans (Nat.sub_le ..))
    · obtain rfl := List.mem_singleton.mp hL
      simp [finalLayer] at hr
      rcases hr with rfl|rfl <;> simp at hj
        <;> omega
  · split at hL
    · simp at hL
    · obtain rfl := List.mem_singleton.mp hL
      obtain rfl := List.mem_singleton.mp hr
      exact List.mem_range.mp hj

theorem guard_out (hn : 4 ≤ n) (A : Finset (Fin (size n))) : guard hn ∉ A.map (emb hn) := by
  intro h
  obtain ⟨i,_,e⟩ := Finset.mem_map.mp h
  have hlt := emb_lt hn i
  have he : (emb hn i).val = n-1 := congrArg Fin.val e
  omega

theorem prefix_eq (hn : 4 ≤ n) (A : Finset (Fin (size n))) :
    eval (Separator.generate (size n)) (coalitionBits (A.map (emb hn) ∪ {selector hn})) =
      eval (Separator.generate (size n)) (coalitionBits A) := by
  apply (reads_inner (size_pos n)).eval_eq
  intro j hj
  let i : Fin (size n) := ⟨j,hj⟩
  rw [Bool.eq_iff_iff]
  change (coalitionBits _).getD (emb hn i).val false = true ↔
    (coalitionBits A).getD i.val false = true
  rw [coalitionBits_fin,coalitionBits_fin,Finset.mem_union,Finset.mem_singleton,
    Finset.mem_map',or_iff_left (emb_ne hn i)]

theorem lifted_iff (hn : 4 ≤ n) (A : Finset (Fin (size n))) :
    witness n (A.map (emb hn) ∪ {selector hn}) ↔ SSOWF.witness (size n) A := by
  rw [formula hn,prefix_eq]
  have h : guard hn ∉ A.map (emb hn) ∪ {selector hn} := by
    simp only [Finset.mem_union,Finset.mem_singleton,guard_out hn A,guard_ne hn,or_self,not_false_eq_true]
  exact ⟨fun e => e.elim And.right (fun k => (h (k _ (guard_ne hn))).elim),
    fun ha => .inl ⟨by simp,ha⟩⟩

/-- Flipping a single input from zero to one changes the output on some coalition. -/
theorem relevant (n : ℕ) (i : Fin n) :
    ∃ A : Finset (Fin n), i ∉ A ∧ ¬ witness n A ∧ witness n (insert i A) := by
  by_cases hn : 4 ≤ n
  · by_cases hi : i = selector hn
    · subst i
      let P := samplePos (size n) (fun _ => false)
      have hs : selector hn ∉ P.map (emb hn) := by
        intro h
        obtain ⟨j,_,e⟩ := Finset.mem_map.mp h
        exact emb_ne hn j e
      refine ⟨P.map (emb hn),hs,?_,?_⟩
      · intro h
        exact ((formula hn _).mp h).elim (fun f => hs f.1)
          (fun g => guard_out hn P (g _ (guard_ne hn)))
      · rw [← Finset.singleton_union,Finset.union_comm,lifted_iff]
        exact samplePos_authorized _ _ (size_pos n)
    · let U := Finset.univ.erase (selector hn)
      have hu (j : Fin n) (hj : j ≠ selector hn) : j ∈ U := by simp [U,hj]
      refine ⟨U.erase i,Finset.notMem_erase _ _,?_,?_⟩
      · intro h
        rcases (formula hn _).mp h with h|h
        · exact Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h.1)
        · exact Finset.notMem_erase _ _ (h i hi)
      · rw [Finset.insert_erase (hu i hi)]
        exact (formula hn U).mpr (.inr hu)
  · have he := small (not_le.mp hn) (Nat.zero_lt_of_lt i.isLt)
    refine ⟨Finset.univ.erase i,Finset.notMem_erase _ _,?_,?_⟩
    · exact fun h => Finset.notMem_erase _ _ ((he _).mp h i)
    · rw [Finset.insert_erase (Finset.mem_univ i)]
      exact (he _).mpr fun _ => Finset.mem_univ _

end SSOWF.Linear
