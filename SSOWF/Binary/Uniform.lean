import SSOWF.Binary.Balance

/-! Polynomial-time generation of the prefix code of every balanced binary tree. -/

namespace SSOWF.Binary
open Turing.MultiTapeTM

def two (c : Bool) (xs : List Tree) (i : ℕ) :=
  let l := xs.getD (2*i) (.lit c)
  if 2*i+1 < xs.length then Tree.gate c l (xs.getD (2*i+1) (.lit c)) else l

lemma pair_map (c : Bool) (xs : List Tree) :
    pair c xs = (List.range ((xs.length + 1) / 2)).map (two c xs) := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton x => simp [pair, two]
  | cons_cons a b xs ih _ =>
    rw [pair, ih, show ((a::b::xs).length+1)/2 = (xs.length+1)/2+1 by simp; omega,
      List.range_succ_eq_map, List.map_cons, List.map_map]
    have hh : two c (a :: b :: xs) 0 = .gate c a b := by
      simp only [two,Nat.mul_zero,List.length_cons,List.getD_cons_zero,List.getD_cons_succ]
      simp
    rw [hh]
    apply congrArg (_ :: ·)
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply,two,Nat.mul_succ,List.length_cons,
      List.getD_cons_succ,Nat.add_lt_add_iff_right]
    split <;> split <;> first | rfl | omega

theorem pair_time (c : Bool) :
    ComputableInPolyTime (pair c) encLayer encLayer := by
  have h : ComputableInPolyTime (fun xs : List Tree =>
      (List.range ((xs.length+1)/2)).map (two c xs)) encLayer encLayer := by
    polytime [encLayer,two]
  exact h.of_enc_eq fun xs => congrArg _ (pair_map c xs)

/-- A merge adds just its operator token. Account for it by crediting one token
to each remaining root. -/
def space (c : Bool) (ts : List Tree) :=
  (encLayer ts).length + 2 * (delimit (Tree.encToken (2,c,0))).length * ts.length

lemma pair_space (c : Bool) (ts : List Tree) : space c (pair c ts) ≤ space c ts := by
  induction ts using List.twoStepInduction with
  | nil | singleton => exact le_rfl
  | cons_cons a b ts ih _ =>
    simp only [space, pair, encLayer, encList_cons, List.length_append, length_delimit,
      List.length_cons, Tree.code_gate, Nat.mul_succ] at ih ⊢
    omega

lemma iteration_bound (c : Bool) (i : ℕ) (ts : List Tree) :
    space c ((pair c)^[i] ts) ≤ space c ts := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (pair_space ..).trans ih

theorem balance_time (c : Bool) : ComputableInPolyTime (balance c) encLayer Tree.enc := by
  have hc : ComputableInPolyTime (fun xs : List Tree => Nat.log 2 xs.length + 1)
      encLayer encUnary := by polytime [encLayer]
  have hs : PolyBounded (fun ts => (encLayer ts).length) (space c) := by
    apply ComputableInPolyTime.polyBounded
    have hh : ComputableInPolyTime (fun ts => encLayer ts) encLayer encBits :=
      .of_eq fun _ => rfl
    have := ComputableInPolyTime.length_list Tree.enc
    polytime [space]
  have iter := ComputableInPolyTime.iterate hc ComputableInPolyTime.id' (pair_time c)
    hs (by
      intro x i _
      exact le_trans (Nat.le_add_right ..) (iteration_bound c i x))
  exact ComputableInPolyTime.listHeadDWithInput iter (ComputableInPolyTime.const (Tree.lit c))

end SSOWF.Binary
