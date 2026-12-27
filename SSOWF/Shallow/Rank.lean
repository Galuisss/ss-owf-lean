import SSOWF.Circuit

/-! Replace every local coordinate of a tagged wire by a bit indicating whether it
is final. The resulting binary number strictly decreases along every dependency,
including dependencies that reset the entire suffix. -/

namespace SSOWF.Shallow
open Separator Secrets MonotoneCircuit

structure Ranking (H : ℕ) (T : Table) where
  rank : ℕ → ℕ
  bound : ∀ i, rank i < H
  drops : ∀ e ∈ T, ∀ o ∈ e.alts, ∀ i ∈ o.refs, rank i < rank e.wire

def height (k : ℕ) := 2^(2^(k+1)-1)

theorem height_succ (k : ℕ) : height (k+1) = height k * height k * 2 := by
  have h : 0 < 2^(k+1) := by positivity
  have e : 2^(k+1+1)-1 = (2^(k+1)-1)+(2^(k+1)-1)+1 := by rw [pow_succ 2 (k+1)]; omega
  unfold height
  rw [e,pow_succ,pow_add]

namespace Ranking

def start : Ranking 1 trivialTable where
  rank _ := 0
  bound _ := Nat.zero_lt_one
  drops := by simp [trivialTable,trivialEntry,Entry.alts,Alt.refs]

variable {w D l M H : ℕ} {T : Table} {f : Source} (P : Ranking H T)

def combine (D l i : ℕ) : ℕ :=
  let v := i / radix (2*l)
  pack 2 (pack H (P.rank (v / D)) (P.rank (v % D)))
    (if i % radix (2*l) = 0 then 1 else 0)

theorem combine_bound (D l i : ℕ) : P.combine D l i < H*H*2 :=
  pack_lt (pack_lt (P.bound _) (P.bound _)) (by split <;> decide)

theorem combine_addr {i j z : ℕ} (hj : j < D) (hz : z < radix (2*l)) :
    P.combine D l (addr D (2*l) i j z) =
      pack 2 (pack H (P.rank i) (P.rank j)) (if z = 0 then 1 else 0) := by
  simp only [combine,addr,pack_div _ hz,pack_mod _ hz,pack_div _ hj,pack_mod _ hj]

theorem extension_drop (V : Valid w D f T) (C : Compact w D M T)
    {N : ℕ} {put : Attach} {e : Entry} (he : e ∈ extend w D l N put T)
    {o : Alt} (ho : o ∈ e.alts) {j : ℕ} (hj : j ∈ o.refs) :
    P.combine D l j < P.combine D l e.wire := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_extend.mp he
  have hB := (V.bounds b hb).2
  have hz : 0 < radix (2*l) := Nat.succ_pos _
  rcases mem_block.mp he with rfl | ⟨d,hd,c,rfl⟩
  · obtain ⟨r,_,s,_,rfl⟩ := mem_terminal.mp ho
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
    have he := digit_lt (List.mem_range.mp hd) (maskBit l r s d)
    have hne : digit d (maskBit l r s d) ≠ 0 := Nat.succ_ne_zero _
    simp only [Entry.wire,terminal,P.combine_addr hB hz,P.combine_addr hB he,hne,ite_false,ite_true]
    exact Nat.add_lt_add_left Nat.zero_lt_one _
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hj
    have hdc := digit_lt hd c
    have hard : digit d c ≠ 0 := Nat.succ_ne_zero _
    simp only [Entry.wire,ordinary,P.combine_addr hB hdc,hard,ite_false]
    by_cases hleft : d < l
    · simp only [hleft,decide_true,ite_true] at hq
      simp only [hleft,decide_true,liftIndex,ite_true,P.combine_addr V.wires hz]
      exact pack_incr (pack_incr (P.drops _ ha _ hq _ hp) (P.bound 0)) (by decide)
    · simp only [hleft,decide_false,Bool.false_eq_true,ite_false] at hq
      have hpd := ((C.bound b hb).2.2 q hq).2.2.2 _ hp
      simp only [hleft,decide_false,liftIndex,Bool.false_eq_true,ite_false,
        P.combine_addr hpd hz,ite_true]
      exact pack_incr (Nat.add_lt_add_left (P.drops _ hb _ hq _ hp) _) (by decide)

def grow (V : Valid w D f T) (C : Compact w D M T) (l N : ℕ) (put : Attach) :
    Ranking (H*H*2) (extend w D l N put T) where
  rank := P.combine D l
  bound := P.combine_bound D l
  drops _ he _ ho _ hj := P.extension_drop V C he ho hj

/-- Once the rank of a wire is below the number of elapsed rounds, its value has
stabilized on every Boolean input. -/
theorem stable (M : ℕ) (x : List Bool) (r s i : ℕ) (hr : P.rank i < r) (hs : P.rank i < s) :
    i ∈ (compile M r T).foldl (MonotoneCircuit.step x) [] ↔
      i ∈ (compile M s T).foldl (MonotoneCircuit.step x) [] := by
  induction r generalizing s i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      have run (m : ℕ) : (compile M (m+1) T).foldl (MonotoneCircuit.step x) [] =
          MonotoneCircuit.step x ((compile M m T).foldl (MonotoneCircuit.step x) []) (layer M T) :=
        by simp only [compile,List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil]
      rw [run,run,mem_layer,mem_layer]
      refine exists_congr fun e => and_congr_right fun he => and_congr_right fun h => ?_
      subst i
      refine exists_congr fun o => and_congr_right fun ho => and_congr_right' ?_
      exact forall_congr' fun j => forall_congr' fun hj =>
        ih s j ((P.drops e he o ho j hj).trans_le (Nat.lt_succ_iff.mp hr))
          ((P.drops e he o ho j hj).trans_le (Nat.lt_succ_iff.mp hs))

include P in
theorem shorten {r : ℕ} (hr : H ≤ r) (M D : ℕ) (x : List Bool) :
    eval (compile M (min D r) T) x = eval (compile M D T) x := by
  rcases le_total D r with h|h
  · rw [min_eq_left h]
  · rw [min_eq_right h,Bool.eq_iff_iff,eval_true,eval_true]
    exact P.stable _ _ _ _ _ ((P.bound _).trans_le hr) ((P.bound _).trans_le (hr.trans h))

end Ranking

noncomputable def ranking (a : ℕ) : (k : ℕ) → Ranking (height k) (table a k)
  | 0 => Ranking.start.grow validTrivial compactTrivial _ _ _
  | k+1 => by
    rw [height_succ,table]
    exact (ranking a k).grow (validTable a k) (compactTable a k) _ _ _

end SSOWF.Shallow
