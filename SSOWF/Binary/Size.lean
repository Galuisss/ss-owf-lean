import SSOWF.Binary.Compile

/-! Binary gate count and the maximum path length after balancing each group. -/

namespace SSOWF.Binary
open MonotoneCircuit (Rule)
open Finset

def bill (r : Rule) := r.2.1.length + r.2.2.length + 1
def charge (l : MonotoneCircuit.Layer) := (l.map bill).sum

lemma input_count (r : Rule) : mass (inputs r) + 1 = bill r := by
  simp [inputs, mass, List.map_map, Function.comp_def, Tree.count, bill]

lemma rule_count (r : Rule) : (conjunction r).count + 1 ≤ bill r := by
  have h := count_balance true (inputs r)
  have := input_count r
  unfold conjunction
  omega

lemma output_count (l : MonotoneCircuit.Layer) (j : ℕ) :
    (output l j).count ≤ charge (group l j) := by
  have h := count_balance false ((group l j).map conjunction)
  have le : mass ((group l j).map conjunction) ≤ charge (group l j) := by
    rw [mass,List.map_map]
    exact List.sum_le_sum (fun i _ => rule_count i)
  unfold output
  omega

lemma group_charge (s : Finset ℕ) (l : MonotoneCircuit.Layer) :
    ∑ j ∈ s, charge (group l j) ≤ charge l := by
  induction l with
  | nil => simp [charge,group]
  | cons r l ih =>
    have h (j : ℕ) : charge (group (r :: l) j) =
        (if r.1 = j then bill r else 0) + charge (group l j) := by
      by_cases he : r.1 = j <;> simp [group,charge,he]
    simp_rw [h]
    rw [sum_add_distrib, sum_ite_eq]
    change _ ≤ bill r + charge l
    apply Nat.add_le_add _ ih
    split <;> simp

lemma layer_count (l : MonotoneCircuit.Layer) : ((layer l).map Tree.count).sum ≤ charge l := by
  rw [layer, List.map_map, ← List.sum_toFinset _ List.nodup_range]
  exact (sum_le_sum fun j _ => output_count l j).trans (group_charge _ l)

theorem gates_le (C : MonotoneCircuit.Code) : gates (compile C) ≤ MonotoneCircuit.gateCount C := by
  rw [gates, compile, List.map_map]
  exact List.sum_le_sum (fun l _ => layer_count l)

lemma layer_length (l : MonotoneCircuit.Layer) : l.length ≤ charge l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons r l ih => change l.length + 1 ≤ bill r + charge l; unfold bill; omega

lemma rule_height (r : Rule) : (conjunction r).height ≤ Nat.log 2 (bill r) + 1 := by
  have hx : ∀ t ∈ inputs r, t.height ≤ 0 := by
    intro t ht
    simp only [inputs,List.mem_append,List.mem_map] at ht
    rcases ht with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> exact le_rfl
  apply (height_balance true hx).trans
  simp only [zero_add]
  exact Nat.add_le_add_right (Nat.log_mono_right (by simp [inputs,bill])) _

lemma output_height (l : MonotoneCircuit.Layer) (j : ℕ) :
    (output l j).height ≤ 2*(Nat.log 2 (charge l)+1) := by
  have hh : ∀ t ∈ (group l j).map conjunction, t.height ≤ Nat.log 2 (charge l)+1 := by
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    have hr' : r ∈ l := (List.mem_filter.mp hr).1
    have h : bill r ≤ charge l := List.le_sum_of_mem (List.mem_map_of_mem hr')
    exact (rule_height r).trans (Nat.add_le_add_right (Nat.log_mono_right h) _)
  have he : ((group l j).map conjunction).length ≤ charge l := by
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (layer_length l)
  rw [two_mul]
  exact (height_balance false hh).trans (Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.log_mono_right he) _) _)

lemma layerDepth_le {l : Layer} {b : ℕ} (h : ∀ t ∈ l, t.height ≤ b) : layerDepth l ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t l ih =>
    rw [List.forall_mem_cons] at h
    exact max_le h.1 (ih h.2)

/-- Every original layer consists of two stages. The degree at either stage
is bounded by the global gate budget. -/
theorem depth_le (C : MonotoneCircuit.Code) :
    depth (compile C) ≤ C.length * (2*(Nat.log 2 (MonotoneCircuit.gateCount C)+1)) := by
  unfold depth compile
  simpa only [List.length_map, smul_eq_mul] using
    (((C.map layer).map layerDepth).sum_le_length_nsmul
      (2*(Nat.log 2 (MonotoneCircuit.gateCount C)+1)) (by
        intro d hd
        obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hd
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hL
        have h : charge l ≤ MonotoneCircuit.gateCount C :=
          List.le_sum_of_mem (List.mem_map_of_mem (f := charge) hl)
        apply layerDepth_le
        intro t ht
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
        exact (output_height l j).trans (Nat.mul_le_mul_left _
          (Nat.add_le_add_right (Nat.log_mono_right h) _))))

end SSOWF.Binary
