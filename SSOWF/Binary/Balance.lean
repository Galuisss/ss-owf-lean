import SSOWF.Binary.Tree

/-! In each round pair adjacent trees. Pass a lone final tree on unchanged. -/

namespace SSOWF.Binary
open SSOWF.Binary.Tree

def pair (c : Bool) : List Tree → List Tree
  | [] => []
  | [x] => [x]
  | x :: y :: xs => gate c x y :: pair c xs

lemma length_pair (c : Bool) (xs : List Tree) :
    (pair c xs).length = (xs.length + 1) / 2 := by
  induction xs using List.twoStepInduction with
  | nil | singleton => norm_num [pair]
  | cons_cons x y xs ih _ => simp only [pair,List.length_cons,ih]; omega

def mass (xs : List Tree) := (xs.map fun t => t.count + 1).sum

lemma mass_pair (c : Bool) (xs : List Tree) : mass (pair c xs) = mass xs := by
  induction xs using List.twoStepInduction with
  | nil | singleton => rfl
  | cons_cons x y xs ih _ =>
    simp only [mass,pair,List.map_cons,List.sum_cons,count] at ih ⊢
    omega

lemma height_pair (c : Bool) {xs : List Tree} {h : ℕ} (hh : ∀ x ∈ xs, x.height ≤ h) :
    ∀ y ∈ pair c xs, y.height ≤ h + 1 := by
  induction xs using List.twoStepInduction with
  | nil => simp [pair]
  | singleton x => simp [pair]; exact Nat.le_succ_of_le (hh _ (by simp))
  | cons_cons x y xs ih _ =>
    simp only [List.forall_mem_cons,pair] at hh ⊢
    exact ⟨Nat.add_le_add_right (max_le hh.1 hh.2.1) _, ih hh.2.2⟩

def value (c : Bool) (x y : Word) (ts : List Tree) :=
  if c then ts.all (Tree.eval x y) else ts.any (Tree.eval x y)

lemma value_pair (c : Bool) (x y : Word) (ts : List Tree) :
    value c x y (pair c ts) = value c x y ts := by
  induction ts using List.twoStepInduction with
  | nil | singleton => rfl
  | cons_cons a b ts ih _ =>
    cases c <;> simp [value,pair,Tree.eval,Bool.and_assoc,Bool.or_assoc] at ih ⊢ <;> rw [ih]

def reduce (c : Bool) (k : ℕ) (xs : List Tree) : Tree :=
  ((pair c)^[k] xs).headD (.lit c)

lemma finish {k : ℕ} {xs : List Tree} (h : xs.length ≤ 2^k) (c : Bool) (x y : Word)
    {d : ℕ} (hd : ∀ t ∈ xs, t.height ≤ d) :
    (reduce c k xs).eval x y = value c x y xs ∧
    (reduce c k xs).count + (if xs.isEmpty then 0 else 1) = mass xs ∧
    (reduce c k xs).height ≤ d + k := by
  induction k generalizing xs d with
  | zero =>
    cases xs using List.twoStepInduction with
    | nil => cases c <;> simp [reduce,value,Tree.eval,mass,count,height]
    | singleton t =>
      have ht := hd t (by simp)
      cases c <;> simp [reduce,value,mass,ht]
    | cons_cons => simp at h
  | succ k ih =>
    rw [pow_succ] at h
    have hp : (pair c xs).length ≤ 2^k := by rw [length_pair]; omega
    have ht := ih hp (height_pair c hd)
    have he : (pair c xs).isEmpty = xs.isEmpty := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.isEmpty_iff, ← List.length_eq_zero_iff,
        ← List.length_eq_zero_iff, length_pair]
      omega
    rw [value_pair, mass_pair, he, show d+1+k = d+(k+1) by omega] at ht
    simpa only [reduce, Function.iterate_succ_apply] using ht

def balance (c : Bool) (xs : List Tree) : Tree :=
  reduce c (Nat.log 2 xs.length + 1) xs

lemma eval_balance (c : Bool) (xs : List Tree) (x y : Word) :
    (balance c xs).eval x y = value c x y xs := by
  have hh : ∀ t ∈ xs, t.height ≤ (xs.map Tree.height).sum :=
    fun _ ht => List.le_sum_of_mem (List.mem_map_of_mem ht)
  exact (finish (Nat.lt_pow_succ_log_self (by decide) _).le c x y hh).1

lemma count_balance (c : Bool) (xs : List Tree) :
    (balance c xs).count + (if xs.isEmpty then 0 else 1) = mass xs := by
  have hh : ∀ t ∈ xs, t.height ≤ (xs.map Tree.height).sum :=
    fun _ ht => List.le_sum_of_mem (List.mem_map_of_mem ht)
  exact (finish (Nat.lt_pow_succ_log_self (by decide) _).le c [] [] hh).2.1

lemma height_balance (c : Bool) {xs : List Tree} {d : ℕ} (hd : ∀ t ∈ xs, t.height ≤ d) :
    (balance c xs).height ≤ d + (Nat.log 2 xs.length + 1) :=
  (finish (Nat.lt_pow_succ_log_self (by decide) _).le c [] [] hd).2.2

end SSOWF.Binary
