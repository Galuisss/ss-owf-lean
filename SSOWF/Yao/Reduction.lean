import SSOWF.Yao.Sample
import CslibFrontier.Crypto.Computational.Stretch

/-! One efficiently sampled hop captures the entire distinguishing advantage up to
a polynomial factor. The proof uses the same advice string on both sides. -/

noncomputable section
namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

variable {G : AccessFamily} (W : Network G) (gen : Word → Word)
    (s : Sampler) (b : Bool)

def reduce (n : ℕ) (D : Word → ProbComp Bool) (z : Word) : ProbComp Bool := do
  let j ← ProbComp.sampleDyadicIndex (W.nodes n)
  if j < W.nodes n then
    W.simulate gen s n b j z >>= D
  else pure false

theorem reduce_eval (n : ℕ) (D : Word → ProbComp Bool) (source : ProbComp Word)
    (next : ℕ → ℕ) (h : ∀ j < W.nodes n,
      source.eval.bind (fun z => (W.simulate gen s n b j z).eval) =
        W.experiment gen s n b (next j)) :
    distinguishingGame source.eval (W.reduce gen s b n D) =
      (PMF.uniformOfFintype (Fin (dyadicSize (W.nodes n)))).bind fun i =>
        if i.val < W.nodes n then
          distinguishingGame (W.experiment gen s n b (next i.val)) D
        else PMF.pure false := by
  rw [← eval_bind_eq_distinguishingGame]
  unfold reduce
  rw [ProbComp.eval_bind_sampleDyadicIndex_guard source (W.nodes n)
    (fun j z => W.simulate gen s n b j z >>= D) false]
  apply PMF.bind_congr_on_support
  intro i _
  split
  · next hi =>
    simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind]
    rw [← PMF.bind_bind, h _ hi]
  · rfl

theorem reduction (n : ℕ) (hs : LegalAt s G n) (D : Word → ProbComp Bool) :
    Game.advantage
      (distinguishingGame (W.experiment gen s n b 0) D)
      (distinguishingGame (W.experiment gen s n b (W.nodes n)) D) =
    (dyadicSize (W.nodes n) : ℝ≥0) * Game.advantage
      (distinguishingGame (generatorEnsemble gen n) (W.reduce gen s b n D))
      (distinguishingGame (uniformList (W.count n*n)) (W.reduce gen s b n D)) := by
  have hreal := W.reduce_eval gen s b n D (gen <$> sampleList n) id (by
    intro j hj
    rw [ProbComp.eval_map, eval_sampleList]
    exact W.simulate_law gen b s hs _ _ _ fun A => W.real_law gen b A hj)
  have hideal := W.reduce_eval gen s b n D (sampleList (W.count n*n)) (·+1) (by
    intro j hj
    rw [eval_sampleList]
    exact W.simulate_law gen b s hs _ _ _ fun A => W.ideal_law gen b A hj)
  rw [ProbComp.eval_map, eval_sampleList] at hreal
  rw [eval_sampleList] at hideal
  rw [generatorEnsemble,hreal,hideal]
  exact Game.advantage_hybrid_average
    (fun j => distinguishingGame (W.experiment gen s n b j) D)
    _ _ (lt_dyadicSize _).le

abbrev DInput := (ℕ × Word) × Word
abbrev TrialArgs := ℕ × ℕ × Word × Word × Word × Word
abbrev encTrial := encProd encUnary (encProd encUnary
  (encProd encBits (encProd encBits (encProd encBits encBits))))

theorem trial_time (hg : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (fun p : TrialArgs =>
      W.trial gen p.1 b p.2.2.1 p.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
      encTrial encBits := by
  have := W.nodes_time
  have := W.count_time
  have := W.uses_time
  have := W.target_time
  have := W.live_time
  have := showTo_time
  realize_ppt [encTrial, trial, hybrid, present, publicRow, erased, openRow, maskRow, payload,
    patch, pads, key]

theorem simulate_time (hg : ComputableInPolyTime gen encBits encBits) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) encBits
      (fun p => W.simulate gen s p.1 b p.2.1 p.2.2) := by
  have := W.trial_time gen b hg
  have := W.nodes_time
  have := W.count_time
  have := s.size_time
  have := s.run_time
  realize_ppt [simulate, packBits]

def transform (D : DInput → ProbComp Bool) (p : DInput) :=
  W.reduce gen s b p.1.1 (fun y => D (p.1,y)) p.2

theorem transform_time (hg : ComputableInPolyTime gen encBits encBits)
    {D : DInput → ProbComp Bool} (hD : IsPPTOn encAdvisedInput encBool D) :
    IsPPTOn encAdvisedInput encBool (W.transform gen s b D) := by
  have := W.nodes_time
  have := W.simulate_time gen s b hg
  unfold encAdvisedInput encAdvisedInputWith at *
  realize_ppt [transform, reduce]

end SSOWF.Yao.Network
