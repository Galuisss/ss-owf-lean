import SSOWF.Circuit

/-! The smaller circuit consumes at most the first sixth root of the inputs. Rounding
down to a power of two keeps the index polynomially related to the security parameter. -/

namespace SSOWF.Linear
open Filter Turing.MultiTapeTM

def size (n : ℕ) := 2^(Nat.log 2 n / 6)

theorem size_pos (n : ℕ) : 0 < size n := by unfold size; positivity

theorem size_six {n : ℕ} (hn : 0 < n) : size n ^ 6 ≤ n := by
  rw [size,← pow_mul]
  exact (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ 6)).trans
    (Nat.pow_log_le_self _ hn.ne')

theorem room {n : ℕ} (hn : 4 ≤ n) : size n ≤ n-2 := by
  have h := (Nat.pow_le_pow_right (size_pos n) (show 2 ≤ 6 by decide)).trans
    (size_six (show 0 < n by omega))
  by_contra hc
  nlinarith [show n ≤ size n + 1 by omega]

theorem size_tendsto : Tendsto size atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [log_grows.eventually (eventually_ge_atTop (6*b))] with n hn
  exact (show b ≤ Nat.log 2 n / 6 by omega).trans Nat.lt_two_pow_self.le

theorem size_lower : ∀ᶠ n in atTop, n ≤ (size n)^12 := by
  filter_upwards [log_grows.eventually (eventually_ge_atTop 6)] with n hn
  rw [size,← pow_mul]
  exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le.trans
    (Nat.pow_le_pow_right (by decide) (by omega))

@[fun_prop] theorem size_time : ComputableInPolyTime size encUnary encUnary := by
  apply ComputableInPolyTime.binary_to_unary_bounded (bound := fun n => n+1)
  · exact ComputableInPolyTime.binary_two_pow.comp (by polytime)
  · polytime
  · intro n
    by_cases hn : n = 0
    · subst n; decide
    · exact (Nat.le_self_pow (by decide : 6 ≠ 0) _).trans
        (Nat.le_succ_of_le (size_six (Nat.pos_of_ne_zero hn)))

end SSOWF.Linear
