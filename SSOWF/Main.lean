import SSOWF.Fixed
import SSOWF.Linear

/-! One and the same family witnesses both implications, also with polynomial advice.
A common selector lets all inputs be pivotal at asymptotic binary gate ratio one. -/

namespace SSOWF
open Cslib.Crypto Filter MonotoneCircuit Turing.MultiTapeTM
open scoped Topology

def LinearSize (G : AccessFamily) : Prop :=
  ∃ gen : ℕ → Code, ComputableInPolyTime gen encUnary encCode ∧
    (∀ n A, eval (gen n) (coalitionBits A) = true ↔ G n A) ∧
    Tendsto (fun n => (gateCount (gen n) : ℝ) / n) atTop (𝓝 1) ∧
    ∀ n (i : Fin n), ∃ A : Finset (Fin n),
      i ∉ A ∧ ¬ G n A ∧ G n (insert i A)

theorem linear_size : LinearSize Linear.witness :=
  ⟨Linear.generate, Linear.uniform_linear⟩

theorem linear_single_sampler (d : Dealer) (hc : d.Decodes Linear.witness)
    (hp : ComputationallyIndistinguishable
      (d.ensemble Linear.sampler false) (d.ensemble Linear.sampler true)) : OWF :=
  Linear.signedWitness.oneWay d hc hp

theorem linear_fixed_advice (d : Dealer) (hc : d.Decodes Linear.witness)
    (hp : d.FixedPrivate Linear.witness) : AdviceOWF :=
  Linear.signedWitness.fixed_necessity d hc hp

theorem linear_necessity : Sharing Linear.witness → OWF :=
  Linear.signedWitness.necessity

theorem linear_advice_necessity : AdviceSharing Linear.witness → AdviceOWF :=
  Linear.signedWitness.necessity_advice

/-- The uniform dealer is quantified after a single explicit monotone access family. -/
theorem main_result :
    ∃ G : AccessFamily, IsMP G ∧ IsMonotoneP G ∧ LinearSize G ∧
      (Sharing G → OWF) ∧ (AdviceSharing G → AdviceOWF) :=
  ⟨Linear.witness, Linear.witness_isMP, mp_sub_monoP Linear.witness_isMP, linear_size,
    linear_necessity, linear_advice_necessity⟩

end SSOWF
