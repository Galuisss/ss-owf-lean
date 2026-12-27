import SSOWF.Binary.Size
import SSOWF.Shallow

/-! An explicit balanced binary implementation for the arbitrary-depth witness.
The final selector layer alone has n binary gates at n ≥ 4. -/

namespace SSOWF.Binary
open Turing.MultiTapeTM Filter
open scoped Topology

private lemma last_count {n : ℕ} (hn : 4 ≤ n) :
    (output (Linear.finalLayer n) 0).count = n := by
  let a : MonotoneCircuit.Rule := (0,[n-2],[0])
  let b : MonotoneCircuit.Rule := (0,(n-1)::List.range (n-2),[])
  have ca : (conjunction a).count = 1 := by
    have h := count_balance true (inputs a)
    rw [show (inputs a).isEmpty = false by rfl] at h
    simp only [Bool.false_eq_true, ite_false] at h
    have e := input_count a
    change mass (inputs a) + 1 = 3 at e
    unfold conjunction
    omega
  have cb : (conjunction b).count + 1 = 1 + (n-2) := by
    have h := count_balance true (inputs b)
    rw [show (inputs b).isEmpty = false by rfl] at h
    simp only [Bool.false_eq_true, ite_false] at h
    have e := input_count b
    have he : bill b = n-2+1+1 := by simp [b,bill]
    unfold conjunction
    omega
  change (balance false [conjunction a,conjunction b]).count = n
  have ho := count_balance false [conjunction a,conjunction b]
  simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.isEmpty_cons,
    Bool.false_eq_true, ite_false] at ho
  omega

lemma last_layer {n : ℕ} (hn : 4 ≤ n) : n ≤ ((layer (Linear.finalLayer n)).map Tree.count).sum := by
  apply List.le_sum_of_mem
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.succ_pos _),rfl⟩,
    last_count hn⟩

def generate (g : ℕ → ℕ) (n : ℕ) := compile (Shallow.generate g n)

theorem generate_time {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (generate g) encUnary encCode :=
  compile_time.comp (Shallow.generate_time hg)

theorem generate_eval (g : ℕ → ℕ) (n : ℕ) (A : Finset (Fin n)) :
    eval (generate g n) (coalitionBits A) = true ↔ Shallow.witness g n A := by
  rw [generate,compile_eval]
  rfl

lemma gate_bound (g : ℕ → ℕ) {n : ℕ} (hn : 4 ≤ n) :
    n ≤ gates (generate g n) ∧ gates (generate g n) ≤ n + 5 * Linear.size n ^ 5 := by
  refine ⟨?_, (gates_le _).trans (Shallow.gate_bound g hn).2⟩
  simp only [generate, compile, Shallow.generate, ite_eq_left hn, gates, List.map_append,
    List.sum_append, List.map_singleton, List.sum_singleton]
  exact (last_layer hn).trans (Nat.le_add_left _ _)

theorem gate_ratio (g : ℕ → ℕ) :
    Tendsto (fun n => (gates (generate g n) : ℝ) / n) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Shallow.gate_ratio g) ?_ (Eventually.of_forall fun n =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr (gates_le _)) (by positivity))
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (one_le_div (by exact_mod_cast show 0 < n by omega)).mpr
    (by exact_mod_cast (gate_bound g hn).1)

theorem depth_bound (g : ℕ → ℕ) {n : ℕ} (hn : 4 ≤ n) :
    depth (generate g n) ≤ (g n + 3) * (2 * (Nat.log 2 n + 4)) := by
  have h : MonotoneCircuit.gateCount (Shallow.generate g n) ≤ n*2*2*2 := by
    have h₁ := (Shallow.gate_bound g hn).2
    have h₂ := (Nat.pow_le_pow_right (Linear.size_pos n) (show 5 ≤ 6 by decide)).trans
      (Linear.size_six (by omega : 0 < n))
    omega
  have hh := Nat.log_mono_right (b := 2) h
  rw [Nat.log_mul_base (by decide) (by omega), Nat.log_mul_base (by decide) (by omega),
    Nat.log_mul_base (by decide) (by omega)] at hh
  exact (depth_le _).trans (Nat.mul_le_mul (Shallow.layers g n) (by omega))

end SSOWF.Binary
