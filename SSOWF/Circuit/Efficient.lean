import SSOWF.Circuit.Storage

/-! Polynomial-time programs over the raw tape and the explicitly framed intermediate
tables. The unary conversions below use their actual numeric bounds. -/

noncomputable section
namespace SSOWF.Separator
open Secrets Turing.MultiTapeTM MonotoneCircuit

@[fun_prop] theorem unary_xor {α : Type} {input : α ↪ List Bool} {x y : α → ℕ}
    (hx : ComputableInPolyTime x input encUnary) (hy : ComputableInPolyTime y input encUnary) :
    ComputableInPolyTime (fun a => x a ^^^ y a) input encUnary := by
  apply ComputableInPolyTime.binary_to_unary_bounded
    (bound := fun a => 2 * (x a + y a + 1))
  · exact ComputableInPolyTime.binary_xor'
      (ComputableInPolyTime.unary_to_binary.comp hx) (ComputableInPolyTime.unary_to_binary.comp hy)
  · polytime
  · intro a
    let n := x a + y a + 1
    have hn := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hp := Nat.pow_log_le_self 2 (show n ≠ 0 by dsimp [n]; omega)
    have hx' : x a < 2^(Nat.log 2 n+1) := (show x a < n by dsimp [n]; omega).trans hn
    have hy' : y a < 2^(Nat.log 2 n+1) := (show y a < n by dsimp [n]; omega).trans hn
    refine (Nat.xor_lt_two_pow hx' hy').le.trans ?_
    rw [pow_succ]
    dsimp [n] at *
    omega

@[fun_prop] theorem depth_time : ComputableInPolyTime depth encUnary encUnary := by
  polytime [depth]

@[fun_prop] theorem cost_time : ComputableInPolyTime cost encUnary encUnary := by
  have hp : ComputableInPolyTime (fun n => 2^(depth n + 1)) encUnary encUnary := by
    apply ComputableInPolyTime.binary_to_unary_bounded (bound := fun n => 2*(n+1))
    · exact ComputableInPolyTime.binary_two_pow.comp (by polytime)
    · polytime
    · intro n
      rw [pow_succ]
      have hd : depth n ≤ Nat.log 2 n := Nat.sub_le ..
      have h := Nat.pow_le_pow_right (n := 2) (by decide) hd
      by_cases hn : n = 0
      · subst n; decide
      · have := Nat.pow_log_le_self 2 hn
        omega
  unfold cost
  polytime

@[fun_prop] theorem scale_time : ComputableInPolyTime scale encUnary encUnary := by
  polytime [scale]

@[fun_prop] theorem ready_time : ComputableInPolyTime ready encUnary encBool := by
  polytime [ready]

@[fun_prop] theorem paramA_time : ComputableInPolyTime paramA encUnary encUnary := by
  polytime [paramA,aOf]

@[fun_prop] theorem paramK_time : ComputableInPolyTime paramK encUnary encUnary := by
  polytime [paramK,kOf]

theorem initial_alphabet_time :
    ComputableInPolyTime (fun n => 2^(2*paramA n)) encUnary encUnary := by
  apply ComputableInPolyTime.binary_to_unary_bounded (bound := fun n => n+1)
  · exact ComputableInPolyTime.binary_two_pow.comp (by polytime)
  · polytime
  · intro n
    have hl : 2*paramA n ≤ letters (paramA n) (paramK n) := Nat.le_add_right ..
    exact (Nat.pow_le_pow_right (by decide) hl).trans
      ((Nat.le_mul_of_pos_left _ (width_pos _ _)).trans (param_fits n))

def initial (p : ℕ × ℕ) : Stage :=
  let l := 2*p.1
  (((radix l,radix (2*l)),l,p.2),extend 1 1 l p.2 (putBase p.2) trivialTable)

def advance (S : Stage) : Stage :=
  let l := S.bits + 2
  let M := S.alph * 4
  (((spanSize S.rows l,spanSize S.wires (2*l)),l,M),
    extend S.rows S.wires l M putStep S.entries)

theorem iterate_stage (a k : ℕ) :
    advance^[k] (initial (a,2^(2*a))) = stage a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [advance,stage,Stage.rows,Stage.bits,Stage.alph,Stage.wires,Stage.entries,
      width,sq,wireCount,letters_succ,table,pow_add (2:ℕ) (letters a k) 2]
    rfl

theorem compiled_time :
    ComputableInPolyTime (fun S : Stage => compile S.alph S.wires S.entries)
      encStage encCode := by
  polytime [compile,layer,pack,Stage.alph,Stage.wires,Stage.entries,Entry.alts,Entry.wire,
    Entry.row,Alt.sym,Alt.refs,encStage,encTable,encEntry,encTag,encAlt,encCode,encLayer,encRule]

theorem selected_time :
    ComputableInPolyTime (fun p : (Stage × List Bool) × ℕ =>
      selected p.1.1.alph p.1.1.entries p.1.2 p.2)
      (encProd (encProd encStage encBits) encUnary) encBool := by
  polytime [selected,matchTag,pack,Stage.alph,Stage.entries,Entry.alts,Entry.tag,Entry.row,
    Alt.sym,Alt.tests,encStage,encTable,encEntry,encTag,encAlt]

end SSOWF.Separator
