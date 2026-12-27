import SSOWF.Sharing

/-! The sampled view as a deterministic computation on a uniform tape. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped Topology

namespace Dealer
variable (d : Dealer) (s : Sampler)

/-- A single bit, the sampling state, then the dealer coins. -/
def output (n : ℕ) (tape : Word) : Word :=
  let state := (tape.drop 1).take (s.size n)
  let r := (tape.drop 1).drop (s.size n)
  packBits state (showTo n (s.run n state) (d.share n (tape.headD false) r))

def challenge : Prediction where
  width n := s.size n + d.coins n + 1
  image := d.output s
  width_time := by
    have := s.size_time
    have := d.coins_time
    polytime
  image_time := by
    have := s.size_time
    have := s.run_time
    have := d.share_time
    have := showTo_time
    realize_ppt [output, packBits]

lemma output_good (n : ℕ) (b : Bool) (t : Bits (s.size n)) (r : Bits (d.coins n)) :
    d.output s n (b :: (List.ofFn t ++ List.ofFn r)) =
      packBits (List.ofFn t) (showTo n (s.run n (List.ofFn t)) (d.share n b (List.ofFn r))) := by
  simp [output, List.drop_append]

lemma split_tape (n : ℕ) (test : Bool → Word → ℝ) :
    avg (fun x : Bits (d.challenge s |>.width n) =>
      test ((List.ofFn x).headD false) ((d.challenge s).image n (List.ofFn x))) =
      avg (fun b : Bool => avg fun t : Bits (s.size n) => avg fun r : Bits (d.coins n) =>
        test b (packBits (List.ofFn t)
          (showTo n (s.run n (List.ofFn t)) (d.share n b (List.ofFn r))))) := by
  change avg (fun x : Bits (s.size n + d.coins n + 1) =>
    (fun w : Word => test (w.headD false) (d.output s n w)) (List.ofFn x)) = _
  rw [tape_succ _ (fun w => test (w.headD false) (d.output s n w))]
  apply avg_congr
  intro b
  rw [tape_add _ _ (fun w => test ((b :: w).headD false) (d.output s n (b :: w)))]
  simp only [output_good, List.headD_cons]

lemma test_lower (D : Distinguisher) (h : Negligible (fun n =>
    Game.advantage (distinguishingGame (d.ensemble s false n) (D n))
      (distinguishingGame (d.ensemble s true n) (D n)))) :
    ∀ᶠ n in atTop, 1/4 ≤ (d.challenge s).pptError n D := by
  let p (b : Bool) (n : ℕ) := distinguishingGame (d.ensemble s b n) (D n)
  have hsmall := negligible_iff_coe.mp h 0
  simp only [pow_zero, one_mul] at hsmall
  filter_upwards [hsmall.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  change (Game.advantage (p false n) (p true n) : ℝ) ≤ 1/2 at hn
  have hp (b : Bool) : (p b n (!b)).toReal =
      avg (fun t : Bits (s.size n) => avg fun r : Bits (d.coins n) =>
        (ProbComp.eval (D n (packBits (List.ofFn t)
          (showTo n (s.run n (List.ofFn t)) (d.share n b (List.ofFn r))))) (!b)).toReal) := by
    unfold p
    rw [distinguishingGame_eq_bind]
    simp only [ensemble, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
      tape_bind_avg, Function.comp_def]
  have he : (d.challenge s).pptError n D =
      avg (fun b : Bool => (p b n (!b)).toReal) := by
    rw [Prediction.pptError, split_tape d s n (fun b y => (ProbComp.eval (D n y) (!b)).toReal)]
    exact avg_congr fun b => (hp b).symm
  rw [Game.coe_advantage] at hn
  change |(p false n true).toReal - (p true n true).toReal| ≤ 1/2 at hn
  rw [he, avg, Fintype.sum_bool, Fintype.card_bool, Bool.not_true, Bool.not_false,
    PMF.toReal_false_eq_one_sub, Nat.cast_ofNat]
  linarith [(abs_le.mp hn).1]

lemma hard (h : ComputationallyIndistinguishable (d.ensemble s false) (d.ensemble s true)) :
    (d.challenge s).Hard :=
  fun D hD => d.test_lower s D (h D hD)

end Dealer
end SSOWF
