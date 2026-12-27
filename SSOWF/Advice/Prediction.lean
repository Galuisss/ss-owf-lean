import SSOWF.Advice.Reindex

/-! The hash-prefix predictor only queries the purported inverter at the original
security parameter, so it uses the very same advice string. -/

noncomputable section
namespace SSOWF.Advice
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Prediction PrefixHash Filter

variable (F : Prediction)

abbrev Args := ((((ℕ × Word) × Word) × Word) × Word) × Word
abbrev encArgs := encProd (encProd (encProd encAdvisedInput encBits) encBits) encBits

def candidate (M : Machine) (p : Args) (j : ℕ) :=
  F.extract (fixed M p.1.1.1.1.2) p.1.1.1.1.1 p.1.1.1.2 p.1.1.2 j (p.1.2.take j) p.2

def winner (M : Machine) (p : Args) :=
  let n := p.1.1.1.1.1
  best (F.width n) (F.image n) (F.extract (fixed M p.1.1.1.1.2) n) p.1.1.1.2
    p.1.1.2 p.1.2 p.2

lemma candidate_time {M : Machine} (he : Fast M) :
    ComputableInPolyTime (fun q : Args × ℕ => candidate F M q.1 q.2)
      (encProd encArgs encUnary) encBits := by
  have := F.width_time
  have := F.schedule_time
  unfold Fast encAdvisedInput encAdvisedInputWith at he
  realize_ppt [candidate, extract, slice, packet, fixed, encArgs, encAdvisedInput, encAdvisedInputWith]

lemma best_time {M : Machine} (he : Fast M) :
    ComputableInPolyTime (winner F M) encArgs encUnary := by
  have := F.width_time
  have := F.image_time
  have hc := candidate_time F he
  unfold winner
  dsimp only [best]
  refine ComputableInPolyTime.findGreatest (by realize_ppt [encArgs,
    encAdvisedInput,encAdvisedInputWith]) ?_
  change ComputableInPolyTime (fun q : Args × ℕ => decide
    (valid (F.width q.1.1.1.1.1.1) (F.image q.1.1.1.1.1.1) q.1.1.1.1.2 q.1.1.1.2 q.2
      (q.1.1.2.take q.2) (candidate F M q.1 q.2) = true)) _ _
  realize_ppt [valid, digest, encArgs, encAdvisedInput, encAdvisedInputWith]

lemma guess_time {M : Machine} (he : Fast M) :
    ComputableInPolyTime (fun p : Args =>
      guess (F.width p.1.1.1.1.1) (F.image p.1.1.1.1.1)
        (F.extract (fixed M p.1.1.1.1.2) p.1.1.1.1.1)
        p.1.1.1.2 p.1.1.2 p.1.2 p.2) encArgs encBool := by
  have hb := SSOWF.Advice.best_time F he
  have hid : ComputableInPolyTime (fun q : Args => q) encArgs encArgs := .of_eq fun _ => rfl
  have hc := candidate_time F he
  exact ComputableInPolyTime.bitsHeadDWithInput
    (hc.comp (hid.prod hb)) (ComputableInPolyTime.const false)

lemma advised_predict {a : ℕ → Word} (ha : PolynomiallyBounded (fun n => (a n).length))
    {M : Machine} (he : Fast M) (c d : ℕ) :
    Advised encBool (F.predict c d (plug M a)) := by
  refine ⟨a,fun q => F.predict c d (fixed M q.1.2) q.1.1 q.2,ha,?_,fun _ _ => rfl⟩
  have := F.width_time
  have := SSOWF.Advice.guess_time F he
  realize_ppt [predict, budget, encAdvisedInput, encAdvisedInputWith]

def Hard : Prop :=
  ∀ D : Distinguisher, Advised encBool D → ∀ᶠ n in atTop, 1/4 ≤ F.pptError n D

theorem hard_of_private (d : Dealer) (s : Sampler)
    (hp : NonuniformlyIndistinguishable (d.ensemble s false) (d.ensemble s true)) :
    Hard (d.challenge s) := by
  intro D hD
  obtain ⟨a,P,ha,hP,e⟩ := hD
  have heq : D = fun n y => P ((n,a n),y) := funext fun n => funext (e n)
  rw [heq]
  exact d.test_lower _ _ (hp a ha P hP)

theorem weak (he : F.Easy) (hh : Hard F) :
    ∃ (f : Word → Word) (q : Polynomial ℕ), ComputableInPolyTime f encBits encBits ∧
      (∀ n, 0 < q.eval n) ∧ weakAt f (fun n => q.eval n) := by
  obtain ⟨g,hg⟩ := he
  obtain ⟨q,hq,hq'⟩ := F.polynomial_choices
  refine ⟨_,q,OneWayReindex.computableInPolyTime_reindex F.schedule_time F.core_time,hq,
    reindex_weak F.core F.schedule_time F.schedule_lb hq ?_⟩
  intro I hI
  obtain ⟨a,c,d,M,ha,hM,hlaw⟩ := seeded hI
  have hpred := advised_predict F ha hM c d
  filter_upwards [hh _ hpred, hg.eventually_le_const
    (show (0:ℝ) < 1/(16*129) by norm_num)] with n hd he
  let game := ProbComp.eval (OneWayReindex.familyInversionGame F.schedule F.core I n)
  have hgame : 1/8 ≤ (choices (F.width n) : ℝ) * (game false).toReal := by
    have hy := (F.predict_bound c d (plug M a) n (g n)).trans
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (F.loss_game hlaw n)
        (by positivity)) le_rfl) le_rfl)
    change _ ≤ _ * (game false).toReal + 1/16 + _ at hy
    linarith
  have hc : 8 * (choices (F.width n) : ℝ) ≤ ((q.eval n : ℕ) : ℝ) := by exact_mod_cast hq' n
  have hl : 1 / ((q.eval n : ℕ) : ℝ) ≤ (game false).toReal := by
    rw [div_le_iff₀ (by exact_mod_cast hq n)]
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ (game false).toReal from
      ENNReal.toReal_nonneg)]
  change (game true).toReal ≤ _
  rw [PMF.toReal_true_eq_one_sub]
  linarith

end SSOWF.Advice
