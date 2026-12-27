import SSOWF.Shallow.Witness

namespace SSOWF.Shallow
open MonotoneCircuit Filter
open scoped Topology

theorem gate_eq (g : ℕ → ℕ) {n : ℕ} (hn : 4 ≤ n) :
    gateCount (generate g n) = gateCount (core g n) + (n+3) := by
  simp [generate,hn,gateCount,Linear.finalLayer]
  omega

theorem gate_bound (g : ℕ → ℕ) {n : ℕ} (hn : 4 ≤ n) :
    n ≤ gateCount (generate g n) ∧ gateCount (generate g n) ≤ n + 5*(Linear.size n)^5 := by
  have hm := pow_pos (Linear.size_pos n) 5
  have h := core_gates g n
  rw [gate_eq g hn]
  omega

theorem gate_ratio (g : ℕ → ℕ) :
    Tendsto (fun n => (gateCount (generate g n) : ℝ) / n) atTop (𝓝 1) := by
  have hm : Tendsto (fun n => (Linear.size n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Linear.size_tendsto
  have hh : Tendsto (fun n => 1 + 5 / (Linear.size n : ℝ)) atTop (𝓝 1) := by
    simpa only [add_zero] using (hm.const_div_atTop 5).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [eventually_ge_atTop 4] with n hn
    exact (one_le_div (by exact_mod_cast show 0 < n by omega)).mpr
      (by exact_mod_cast (gate_bound g hn).1)
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn' : 0 < n := by omega
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn'
  have hmr : 0 < (Linear.size n : ℝ) := by exact_mod_cast Linear.size_pos n
  have h : gateCount (generate g n) * Linear.size n ≤ n * Linear.size n + 5 * n := by
    apply (Nat.mul_le_mul_right _ (gate_bound g hn).2).trans
    rw [add_mul,mul_assoc,← pow_succ]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Linear.size_six hn')) _
  rw [← sub_le_iff_le_add',le_div_iff₀ hmr,sub_mul,one_mul,div_mul_eq_mul_div,
    sub_le_iff_le_add,div_le_iff₀ hnr]
  have h' : (gateCount (generate g n) : ℝ) * Linear.size n ≤
      n * (Linear.size n : ℝ) + 5 * n := by exact_mod_cast h
  nlinarith

end SSOWF.Shallow
