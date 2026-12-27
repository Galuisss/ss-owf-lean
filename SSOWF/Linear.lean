import SSOWF.Linear.Gates
import SSOWF.Linear.Sampler

/-! The all-input witness. The displayed circuit generator has asymptotic gate ratio
one, and flipping any designated input can change the output. The matching sampler
and the fixed auxiliary coalition are bundled in `SSOWF.Linear.signedWitness`. -/

namespace SSOWF.Linear
open MonotoneCircuit Turing.MultiTapeTM Filter
open scoped Topology

theorem uniform_linear :
    ComputableInPolyTime generate encUnary encCode ∧
    (∀ n A, eval (generate n) (coalitionBits A) = true ↔ witness n A) ∧
    Tendsto (fun n => (gateCount (generate n) : ℝ) / n) atTop (𝓝 1) ∧
    ∀ n (i : Fin n), ∃ A : Finset (Fin n),
      i ∉ A ∧ ¬ witness n A ∧ witness n (insert i A) :=
  ⟨generate_time,fun _ _ => Iff.rfl,gate_ratio,relevant⟩

end SSOWF.Linear
