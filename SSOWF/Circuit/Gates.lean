import SSOWF.Circuit.Size
import SSOWF.Circuit.Witness

/-! An explicit binary gate bound for the unrolled witness. -/

namespace SSOWF.Separator
open Secrets MonotoneCircuit

private theorem sum_bound {α : Type} {xs : List α} {f : α → ℕ} {b : ℕ}
    (h : ∀ a ∈ xs, f a ≤ b) : (xs.map f).sum ≤ xs.length * b := by
  simpa only [List.length_map,smul_eq_mul] using
    (xs.map f).sum_le_length_nsmul b (by simpa only [List.forall_mem_map])

theorem Compact.gates {w D M n : ℕ} {T : Table} (H : Compact w D M T)
    (hM : 0 < M) (hn : w*M ≤ n) : gateCount (compile M D T) ≤ 2*n^5 := by
  have hw : w ≤ n := (Nat.le_mul_of_pos_right w hM).trans hn
  have hl : (layer M T).length ≤ D*(M*M) := by
    rw [layer,List.length_flatMap,← H.entries]
    apply sum_bound
    intro a ha
    simpa only [List.length_map] using (H.bound _ ha).2.1
  have ht : ((layer M T).map fun r => r.2.1.length + r.2.2.length + 1).sum ≤
      D*(M*M)*(2*w) := by
    refine (sum_bound (b := 2*w) ?_).trans (Nat.mul_le_mul_right _ hl)
    intro r hr
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
    have h := ((H.bound a ha).2.2 o ho).2.2.1
    change 1 + o.refs.length + 1 ≤ 2*w
    omega
  have hcount : gateCount (compile M D T) ≤ D*(D*(M*M)*(2*w)) := by
    unfold gateCount compile
    rw [List.map_replicate,List.sum_replicate,smul_eq_mul]
    exact Nat.mul_le_mul_left _ ht
  calc
    _ ≤ _ := hcount
    _ ≤ w*w*(w*w*(M*M)*(2*w)) := Nat.mul_le_mul H.wires
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ H.wires))
    _ = 2*w^3*(w*M)^2 := by ring
    _ ≤ 2*n^3*n^2 := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
      (Nat.pow_le_pow_left hn _)
    _ = _ := by ring

theorem gate_bound (n : ℕ) : gateCount (generate n) ≤ 2*(n+1)^5 := by
  unfold generate
  split
  · exact (compactTable _ _).gates (by positivity) (param_fits n)
  · change 2 ≤ _
    exact Nat.le_mul_of_pos_right _ (by positivity)

end SSOWF.Separator
