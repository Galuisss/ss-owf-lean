import SSOWF.Shallow.Gates
import SSOWF.Shallow.Sampler

/-! An all-input separator for any polynomial-time layer budget encoded in binary.
For a budget tending to infinity, `SSOWF.Shallow.signedWitness` supplies the samples
and the unbounded recursion level needed for the entropy argument. -/

namespace SSOWF.Shallow
open MonotoneCircuit Turing.MultiTapeTM Filter
open scoped Topology

theorem uniform_shallow {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (generate g) encUnary encCode ∧
    (∀ n A, eval (generate g n) (coalitionBits A) = true ↔ witness g n A) ∧
    Tendsto (fun n => (gateCount (generate g n) : ℝ) / n) atTop (𝓝 1) ∧
    (∀ n, (generate g n).length ≤ g n + 3) ∧
    ∀ n (i : Fin n), ∃ A : Finset (Fin n),
      i ∉ A ∧ ¬ witness g n A ∧ witness g n (insert i A) :=
  ⟨generate_time hg,fun _ _ => Iff.rfl,gate_ratio g,layers g,relevant g⟩

end SSOWF.Shallow
