import SSOWF.Main
import SSOWF.Yao
import SSOWF.Binary

/-! Main statements with explicit gate and depth bounds. Both generators below
produce descriptions of the same predicate on every coalition. -/

namespace SSOWF
open Turing.MultiTapeTM Filter
open scoped Topology

/-- A P-uniform binary monotone circuit generator. Its output explicitly encodes
each AND and OR and each use of a wire. -/
def IsBinaryMP (G : AccessFamily) : Prop :=
  ∃ gen : ℕ → Binary.Code, ComputableInPolyTime gen encUnary Binary.encCode ∧
    ∀ n A, Binary.eval (gen n) (coalitionBits A) = true ↔ G n A

theorem mp_binary {G : AccessFamily} (h : IsMP G) : IsBinaryMP G := by
  obtain ⟨gen,ht,he⟩ := h
  exact ⟨fun n => Binary.compile (gen n), Binary.compile_time.comp ht, by
    intro n A
    rw [Binary.compile_eval, he]⟩

theorem css_binary_implies_owf (h : CSS IsBinaryMP) : OWF :=
  witness_implies_owf (h witness (mp_binary witness_isMP))

theorem advice_css_binary_implies_owf (h : AdviceCSS IsBinaryMP) : AdviceOWF :=
  witness_advice_implies_owf (h witness (mp_binary witness_isMP))

def DepthBounds (G : AccessFamily) (g : ℕ → ℕ) : Prop :=
  (∃ gen : ℕ → Binary.Code, ComputableInPolyTime gen encUnary Binary.encCode ∧
    (∀ n A, Binary.eval (gen n) (coalitionBits A) = true ↔ G n A) ∧
    Tendsto (fun n => (Binary.gates (gen n) : ℝ) / n) atTop (𝓝 1) ∧
    (∀ n ≥ 4, Binary.depth (gen n) ≤ (g n + 3) * (2 * (Nat.log 2 n + 4)))) ∧
  (∃ gen : ℕ → MonotoneCircuit.Code,
    ComputableInPolyTime gen encUnary MonotoneCircuit.encCode ∧
    (∀ n A, MonotoneCircuit.eval (gen n) (coalitionBits A) = true ↔ G n A) ∧
    Tendsto (fun n => (MonotoneCircuit.gateCount (gen n) : ℝ) / n) atTop (𝓝 1) ∧
    (∀ n, (gen n).length ≤ g n + 3)) ∧
  ∀ n (i : Fin n), ∃ A : Finset (Fin n), i ∉ A ∧ ¬ G n A ∧ G n (insert i A)

theorem explicit_depth {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encNat) :
    DepthBounds (Shallow.witness g) g :=
  ⟨⟨Binary.generate g, Binary.generate_time hg, Binary.generate_eval g,
    Binary.gate_ratio g, fun _ => Binary.depth_bound g⟩,
    ⟨Shallow.generate g,Shallow.generate_time hg,fun _ _ => Iff.rfl,
      Shallow.gate_ratio g,Shallow.layers g⟩,Shallow.relevant g⟩

theorem shallow_equivalences {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encNat) (hlim : Tendsto g atTop atTop) :
    (Sharing (Shallow.witness g) ↔ OWF) ∧ (AdviceSharing (Shallow.witness g) ↔ AdviceOWF) :=
  ⟨⟨(Shallow.signedWitness hg hlim).necessity,
    fun h => owf_implies_css_mP h _ (Shallow.witness_isMP hg)⟩,
    ⟨(Shallow.signedWitness hg hlim).necessity_advice,
    fun h => advice_owf_implies_css_mP h _ (Shallow.witness_isMP hg)⟩⟩

/-- Full uniform theorem, advice variant, and the slowly growing depth allowance.
The access family is fixed before quantifying over sharing schemes. -/
theorem theorem_one_full :
    (CSS IsMP ↔ OWF) ∧ (CSS IsMonotoneP → OWF) ∧
    (AdviceCSS IsMP ↔ AdviceOWF) ∧ (AdviceCSS IsMonotoneP → AdviceOWF) ∧
    ∀ g : ℕ → ℕ, ComputableInPolyTime g encUnary encNat → Tendsto g atTop atTop →
      ∃ G : AccessFamily, IsMP G ∧ IsBinaryMP G ∧ DepthBounds G g ∧
        (Sharing G ↔ OWF) ∧ (AdviceSharing G ↔ AdviceOWF) := by
  refine ⟨css_mP_iff_owf,css_monotoneP_implies_owf,advice_css_mP_iff_owf,
    advice_css_monotoneP_implies_owf,fun g hg hlim => ?_⟩
  exact ⟨Shallow.witness g,Shallow.witness_isMP hg,mp_binary (Shallow.witness_isMP hg),
    explicit_depth hg,shallow_equivalences hg hlim⟩

end SSOWF
