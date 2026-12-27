import SSOWF.Shallow.Rank
import SSOWF.Linear.Schedule

/-! The depth allowance is read in binary at the original security length. Only two
logarithms and a minimum with the wire count are converted to unary. -/

namespace SSOWF.Shallow
open Secrets Separator Filter Turing.MultiTapeTM

def base (n : ℕ) := paramA (Linear.size n)
def level (g : ℕ → ℕ) (n : ℕ) :=
  min (paramK (Linear.size n)) (Nat.log 2 (Nat.log 2 (g n)) - 1)
def plan (g : ℕ → ℕ) (n : ℕ) := stage (base n) (level g n)
def rounds (g : ℕ → ℕ) (n : ℕ) := min (plan g n).wires (g n + 2)

variable {g : ℕ → ℕ}

theorem level_le (g : ℕ → ℕ) (n : ℕ) : level g n ≤ paramK (Linear.size n) := min_le_left ..

theorem height_le (g : ℕ → ℕ) (n : ℕ) : height (level g n) ≤ g n + 2 := by
  have h : level g n ≤ Nat.log 2 (Nat.log 2 (g n)) - 1 := min_le_right ..
  by_cases hz : level g n = 0
  · rw [hz,show height 0 = 2 by decide]; omega
  have hi : level g n+1 ≤ Nat.log 2 (Nat.log 2 (g n)) := by omega
  have := Nat.log_le_self 2 (Nat.log 2 (g n))
  have := Nat.log_le_self 2 (g n)
  have hp : 2^(level g n+1) ≤ Nat.log 2 (g n) :=
    (Nat.pow_le_pow_right (by decide) hi).trans (Nat.pow_log_le_self _ (by omega))
  exact (Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ 1).trans hp)).trans
    ((Nat.pow_log_le_self _ (by omega)).trans (Nat.le_add_right _ _))

theorem level_deep (hlim : Tendsto g atTop atTop) : Tendsto (level g) atTop atTop := by
  apply tendsto_atTop.mpr
  intro j
  filter_upwards [Linear.size_tendsto.eventually ready_eventually,
    (kOf_grows.comp Linear.size_tendsto).eventually (eventually_ge_atTop j),
    (log_grows.comp (log_grows.comp hlim)).eventually (eventually_ge_atTop (j+1))]
    with n hr hk hg
  rw [level,paramK,ite_eq_left hr]
  exact le_min hk (Nat.le_sub_one_of_lt hg)

theorem capped (g : ℕ → ℕ) : ∀ᶠ n in atTop, level g n ≤ kOf (Linear.size n) := by
  filter_upwards [Linear.size_tendsto.eventually ready_eventually] with n hn
  rw [level,paramK,ite_eq_left hn]
  exact min_le_left ..

theorem fits (g : ℕ → ℕ) (n : ℕ) :
    width (base n) (level g n) * 2^letters (base n) (level g n) ≤ Linear.size n := by
  have h := level_le g n
  have hl : letters (base n) (level g n) ≤ letters (base n) (paramK (Linear.size n)) := by
    unfold letters
    omega
  refine (Nat.mul_le_mul (Storage.width_mono _ h) (Nat.pow_le_pow_right (by decide) hl)).trans ?_
  by_cases hr : ready (Linear.size n) = true
  · simpa only [base,paramA,paramK,ite_eq_left hr] using Separator.fits hr
  · rw [base,paramA,paramK,ite_eq_right hr,ite_eq_right hr]
    exact Linear.size_pos n

theorem level_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (level g) encUnary encUnary := by
  open ComputableInPolyTime in
    exact unary_min.comp ((paramK_time.comp Linear.size_time).prod
      (unary_sub' (unary_log_two.comp (binary_log_two.comp hg)) (const 1)))

theorem plan_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (plan g) encUnary encStage := by
  have hinit := (initial_time.comp (paramA_time.prod initial_alphabet_time)).comp Linear.size_time
  have h := ComputableInPolyTime.iterate (level_time hg) hinit advance_time
    (Storage.polynomial.comp Linear.size_time.polyBounded_length) (by
      intro n j hj
      simp only [Function.comp_apply,iterate_stage]
      exact Storage.intermediate (hj.trans (level_le g n)))
  unfold plan base
  simpa only [Function.comp_apply,iterate_stage] using h

theorem rounds_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (rounds g) encUnary encUnary := by
  open ComputableInPolyTime in
    have hd := (plan_time hg).fst'.fst'.snd'
    have hd' := unary_to_binary.comp hd
    have hg' : ComputableInPolyTime (fun n => g n + 2) encUnary encNat :=
      binary_add.comp (hg.prod (const 2))
    apply binary_to_unary_bounded _ hd (fun n => min_le_left _ _)
    simp only [min_def]
    exact ite_decide (binary_le.comp (hd'.prod hg')) hd' hg'

end SSOWF.Shallow
