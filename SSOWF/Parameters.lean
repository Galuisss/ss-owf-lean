import Words.Reduction
import Cslib.Foundations.Data.Nat.PolynomialBound

/-! Use the integer schedule of the upstream project. The extra factor saved by
keeping the minus one in its width estimate makes the entropy error vanish. -/

noncomputable section
namespace SSOWF
open Secrets Filter
open scoped Topology

lemma log_grows : Tendsto (Nat.log 2) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (2^b : ℕ)] with n hn
  exact Nat.le_log_of_pow_le (by decide) hn

lemma kOf_grows : Tendsto kOf atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  have ht := log_grows.comp log_grows
  filter_upwards [(log_grows.comp ht).eventually (eventually_ge_atTop (16*12+8)),
    ht.eventually (eventually_ge_atTop (4*b+1))] with n hn hb
  have h := (estimates 12 (Nat.log 2 n) (by decide) hn).2.2.2
  change 4*b+1 ≤ Nat.log 2 (Nat.log 2 n) at hb
  unfold kOf
  omega

lemma good_parameters : ∀ᶠ n : ℕ in atTop,
    1 ≤ aOf n ∧ Nat.log 2 n + 1 ≤ 3*aOf n ∧
    ∀ k ≤ kOf n, factor (aOf n) k ≤ ((2:ℝ) ^ Nat.log 2 (Nat.log 2 n))⁻¹ := by
  have ht := log_grows.comp log_grows
  filter_upwards [(log_grows.comp ht).eventually (eventually_ge_atTop (16*12+8))] with n hlarge
  let L := Nat.log 2 n
  let t := Nat.log 2 L
  obtain ⟨hsize, hscale, h₁, _⟩ := estimates 12 L (by decide) hlarge
  change 1 ≤ scale L ∧ L + 1 ≤ 3*scale L ∧ ∀ k ≤ depth L,
    factor (scale L) k ≤ ((2:ℝ)^t)⁻¹
  refine ⟨by omega, by omega, ?_⟩
  intro k hk
  let m := (t+2) * (2^(k+1) - 1)
  have hm : m + (t+2) ≤ cost L := by
    unfold m cost t
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hw : width (scale L) k ≤ 2^m :=
    width_bound _ _ L t (by omega) (Nat.lt_pow_succ_log_self (by decide) _)
  have hf : width (scale L) k ^ 3 * 2^t ≤ 2^(scale L) := by
    apply (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw 3)).trans
    rw [← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [factor, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hf

lemma factor_tendsto {s k : ℕ → ℕ} (hs : Tendsto s atTop atTop)
    (hk : ∀ᶠ n in atTop, k n ≤ kOf (s n)) :
    Tendsto (fun n => factor (aOf (s n)) (k n)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (((tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num)).comp
      ((log_grows.comp log_grows).comp hs)).inv_tendsto_atTop) ?_ ?_
  · exact Eventually.of_forall fun n => by unfold factor; positivity
  · filter_upwards [hs.eventually good_parameters, hk] with n hn h using hn.2.2 _ h

lemma dominates {f s k : ℕ → ℕ} (hf : Cslib.PolynomiallyBounded f)
    (hs : Tendsto s atTop atTop) (hl : ∃ c : ℕ, ∀ᶠ n in atTop, n ≤ s n ^ c)
    (hk : Tendsto k atTop atTop) :
    ∀ᶠ n in atTop, (f n : ℝ) ≤ denom (aOf (s n)) (k n) := by
  obtain ⟨d,hd⟩ := hf
  obtain ⟨c,hc⟩ := hl
  filter_upwards [hd,hc,hs.eventually good_parameters,hk.eventually
      (eventually_ge_atTop (3*(c*d)))] with n hn h hparam hlarge
  have hlog := hparam.2.1
  have he : f n ≤ 2^(aOf (s n) * (k n + 1)) := calc
    _ ≤ (s n ^ c)^d := hn.trans (Nat.pow_le_pow_left h d)
    _ = s n ^ (c*d) := (pow_mul ..).symm
    _ ≤ (2^(Nat.log 2 (s n)+1))^(c*d) :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) _).le _
    _ ≤ _ := by
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply (Nat.mul_le_mul_right _ hlog).trans
      rw [mul_assoc, mul_left_comm]
      exact Nat.mul_le_mul_left _ (by omega)
  rw [denom, ← pow_mul]
  exact_mod_cast he

end SSOWF
