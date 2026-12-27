import SSOWF.Game

/-! From prediction to an ordinary length-preserving one-way function. -/

noncomputable section
namespace SSOWF
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter PrefixHash

/-- One polynomial-time function on all bit strings. The experiment accepts every
preimage and supplies the input length to each uniform strict PPT inverter. -/
def OWF : Prop := ∃ f : Word → Word, OneWay f ∧ ∀ x, (f x).length = x.length

namespace Prediction
variable (F : Prediction)

lemma polynomial_choices :
    ∃ q : Polynomial ℕ, (∀ n, 0 < q.eval n) ∧ ∀ n, 8 * choices (F.width n) ≤ q.eval n := by
  obtain ⟨p,hp⟩ := F.width_time.polyBounded_length.exists_polynomial
  simp only [encUnary_apply, List.length_replicate] at hp
  refine ⟨Polynomial.C 16 * (p + 1), ?_, ?_⟩
  · intro n
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
    omega
  · intro n
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one]
    have := choices_le (F.width n)
    have := hp n
    omega

theorem weak (h : F.Easy) (hs : F.Hard) :
    WeakOneWay (OneWayReindex.reindex F.schedule F.core) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨q,hq,hq'⟩ := F.polynomial_choices
  refine OneWayReindex.weakOneWay F.schedule_time F.schedule_lb F.core_time hq ?_
  intro I hI
  obtain ⟨D,hD,hr⟩ := F.simulation hI
  filter_upwards [hs D hD, hg.eventually_le_const
    (show (0:ℝ) < 1/(16*129) by norm_num)] with n hd he
  let game := ProbComp.eval (OneWayReindex.familyInversionGame F.schedule F.core I n)
  have hgame : 1/8 ≤ (choices (F.width n) : ℝ) * (game false).toReal := by
    have hy := hr n (g n)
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

theorem oneWay (h : F.Easy) (hs : F.Hard) : OWF := by
  obtain ⟨_,hg⟩ := (F.weak h hs).exists_oneWay
  exact hg.exists_lengthPreserving

end Prediction
end SSOWF
