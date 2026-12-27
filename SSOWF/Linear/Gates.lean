import SSOWF.Linear.Witness

/-! The smaller separator contributes at most sixty-four times the fifth power of the
new index. The last layer contributes n + 3 to the binary gate budget. -/

namespace SSOWF.Linear
open MonotoneCircuit Filter
open scoped Topology

theorem gate_eq {n : ℕ} (hn : 4 ≤ n) :
    gateCount (generate n) = gateCount (Separator.generate (size n)) + (n+3) := by
  simp [generate,hn,gateCount,finalLayer]
  omega

theorem gate_bound {n : ℕ} (hn : 4 ≤ n) :
    n ≤ gateCount (generate n) ∧ gateCount (generate n) ≤ n + 67 * (size n)^5 := by
  have hm := size_pos n
  have h : gateCount (Separator.generate (size n)) ≤ 64 * size n ^ 5 := by
    calc
      _ ≤ 2 * (size n + 1)^5 := Separator.gate_bound _
      _ ≤ 2 * (2*size n)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by ring
  have hp : 0 < size n ^ 5 := pow_pos hm _
  rw [gate_eq hn]
  omega

private theorem ratio_bound {n : ℕ} (hn : 4 ≤ n) :
    1 ≤ (gateCount (generate n) : ℝ) / n ∧
    (gateCount (generate n) : ℝ) / n ≤ 1 + 67 / (size n : ℝ) := by
  have hn' : 0 < n := by omega
  have hm := size_pos n
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hmr : 0 < (size n : ℝ) := by exact_mod_cast hm
  obtain ⟨hlo,hhi⟩ := gate_bound hn
  have h : gateCount (generate n) * size n ≤ n * size n + 67 * n := by
    apply (Nat.mul_le_mul_right _ hhi).trans
    rw [add_mul,mul_assoc,← pow_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (size_six hn')) _
  refine ⟨(one_le_div hnr).mpr (by exact_mod_cast hlo),?_⟩
  rw [← sub_le_iff_le_add',le_div_iff₀ hmr,sub_mul,one_mul,div_mul_eq_mul_div,
    sub_le_iff_le_add,div_le_iff₀ hnr]
  have h' : (gateCount (generate n) : ℝ) * size n ≤ n * (size n : ℝ) + 67 * n := by
    exact_mod_cast h
  nlinarith

theorem gate_ratio :
    Tendsto (fun n => (gateCount (generate n) : ℝ) / n) atTop (𝓝 1) := by
  have hm : Tendsto (fun n => (size n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp size_tendsto
  have hh : Tendsto (fun n => 1 + 67 / (size n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hm.const_div_atTop 67).const_add 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    ((eventually_ge_atTop 4).mono fun _ hn => (ratio_bound hn).1)
    ((eventually_ge_atTop 4).mono fun _ hn => (ratio_bound hn).2)

end SSOWF.Linear
