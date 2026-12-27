import SSOWF.Sharing
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

/-! Encode a security parameter and a party count as one larger party count.
The spare position is a public selector for the padded circuit. -/

namespace SSOWF.Grid
open Turing.MultiTapeTM Cslib Filter Cslib.Crypto

abbrev Param := ℕ × ℕ
abbrev encParam : Param ↪ Word := encProd encUnary encUnary

def index (p : Param) := Nat.pair p.1 p.2 + 1
def decode (m : ℕ) := Nat.unpair (m-1)
def count (m : ℕ) := (decode m).2

@[simp] theorem decode_index (p : Param) : decode (index p) = p := by simp [index, decode]
@[simp] theorem count_index (p : Param) : count (index p) = p.2 := by simp [count]

theorem count_lt {m : ℕ} (h : 0 < m) : count m < m :=
  (Nat.unpair_right_le (m-1)).trans_lt (by omega)

theorem lt_index (p : Param) : p.2 < index p :=
  Nat.lt_succ_of_le (Nat.right_le_pair ..)

theorem sec_lt_index (p : Param) : p.1 < index p :=
  Nat.lt_succ_of_le (Nat.left_le_pair ..)

@[fun_prop] theorem index_time : ComputableInPolyTime index encParam encUnary :=
  ComputableInPolyTime.unary_add' ComputableInPolyTime.unary_pair
    (ComputableInPolyTime.const 1)

@[fun_prop] theorem decode_time : ComputableInPolyTime decode encUnary encParam := by
  polytime [decode, encParam]

@[fun_prop] theorem count_time : ComputableInPolyTime count encUnary encUnary :=
  decode_time.snd'

theorem grows (N : ℕ → ℕ) : Tendsto (fun k => index (k,N k)) atTop atTop :=
  tendsto_atTop_mono (f := id) (fun k => (sec_lt_index (k,N k)).le) tendsto_id

theorem negligible_index {ε : ℕ → NNReal} (h : Negligible ε) (N : ℕ → ℕ) :
    Negligible (fun k => ε (index (k,N k))) :=
  h.comp_of_polynomial_bound (grows N) PolynomiallyBounded.id
    (Eventually.of_forall fun k => (sec_lt_index (k,N k)).le)

end SSOWF.Grid
