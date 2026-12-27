import SSOWF.Circuit.Table

/-! A wire whose tag holds must accept the word and reject the complement. We express this
locally, as a condition on its alternatives. Only the positive induction needs the strict
order on predecessor labels. -/

noncomputable section
namespace SSOWF.Separator
open Secrets

structure Correct (T : Table) (t : Tape) (i sym : ℕ) (os : List Alt) : Prop where
  select : ∃ o ∈ os, Holds t o.tests
  hit : ∀ o ∈ os, Holds t o.tests → o.sym = sym ∧ ∀ j ∈ o.refs, i < j ∧ Live T t j
  miss : ∀ o ∈ os, o.sym ≠ sym → ∃ j ∈ o.refs, Live T t j

structure Valid (w D : ℕ) (f : Source) (T : Table) : Prop where
  rows : 0 < w
  wires : 0 < D
  bounds : ∀ a ∈ T, a.row < w ∧ a.wire < D
  unique : ∀ a ∈ T, ∀ b ∈ T, a.wire = b.wire → a = b
  zero : ∀ t, Live T t 0
  cover : ∀ t i, i < w → ∃ a ∈ T, a.row = i ∧ Holds t a.tag
  correct : ∀ t a, a ∈ T → Holds t a.tag → Correct T t a.wire (f t a.row) a.alts

variable {w D l M d : ℕ} {a b e e' : Entry} {put : Attach} {T : Table}
  {t : Tape} {f : Source} {bit : Bool}

private theorem block_bound (ha : a.row < w) (hb : b.row < w)
    (ha' : a.wire < D) (hb' : b.wire < D) (he : e ∈ blockTable w D l M put a b) :
    e.row < spanSize w l ∧ e.wire < spanSize D (2*l) := by
  rcases mem_block.mp he with rfl | ⟨d,hd,c,rfl⟩
  · exact ⟨addr_lt ha hb (Nat.succ_pos _), addr_lt ha' hb' (Nat.succ_pos _)⟩
  · exact ⟨addr_lt ha hb (Nat.succ_lt_succ hd), addr_lt ha' hb' (digit_lt hd c)⟩

private theorem block_wire (he : e ∈ blockTable w D l M put a b) :
    ∃ z < radix (2*l), e.wire = addr D (2*l) a.wire b.wire z := by
  rcases mem_block.mp he with rfl | ⟨d,hd,c,rfl⟩
  · exact ⟨0, Nat.succ_pos _, rfl⟩
  · exact ⟨_, digit_lt hd c, rfl⟩

private theorem block_unique (he : e ∈ blockTable w D l M put a b)
    (he' : e' ∈ blockTable w D l M put a b) (h : e.wire = e'.wire) : e = e' := by
  rcases mem_block.mp he with rfl | ⟨d,_,c,rfl⟩ <;>
    rcases mem_block.mp he' with rfl | ⟨d',_,c',rfl⟩
  · rfl
  · have hz : 0 = digit d' c' := Nat.add_left_cancel h
    exact (Nat.succ_ne_zero _ hz.symm).elim
  · have hz : digit d c = 0 := Nat.add_left_cancel h
    exact (Nat.succ_ne_zero _ hz).elim
  · obtain ⟨rfl,rfl⟩ := (digit_eq (d := d) (d' := d') (b := c) (b' := c')).mp
      (Nat.add_left_cancel h)
    rfl

namespace Valid

variable (V : Valid w D f T)
include V

theorem extend_unique (he : e ∈ extend w D l M put T)
    (he' : e' ∈ extend w D l M put T) (h : e.wire = e'.wire) : e = e' := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_extend.mp he
  obtain ⟨a',ha',b',hb',he'⟩ := mem_extend.mp he'
  obtain ⟨z,hz,ez⟩ := block_wire he
  obtain ⟨z',hz',ez'⟩ := block_wire he'
  obtain ⟨h₁,h₂,_⟩ := (addr_eq (V.bounds _ hb).2 (V.bounds _ hb').2 hz hz').mp
    (ez.symm.trans (h.trans ez'))
  obtain rfl := V.unique a ha a' ha' h₁
  obtain rfl := V.unique b hb b' hb' h₂
  exact block_unique he he' h

theorem extend_zero (t : Tape) : Live (extend w D l M put T) t 0 := by
  obtain ⟨a,ha,hza,hta⟩ := V.zero (leftTape w l t)
  obtain ⟨b,hb,hzb,htb⟩ := V.zero (rightTape w l t a.row)
  refine ⟨_,mem_extend_terminal ha hb,?_,holds_both.mpr ⟨hta,htb⟩⟩
  change addr D (2*l) a.wire b.wire 0 = 0
  rw [hza,hzb,addr_zero]

theorem extend_cover (t : Tape) (x : ℕ) (hx : x < spanSize w l) :
    ∃ e ∈ extend w D l M put T, e.row = x ∧ Holds t e.tag := by
  obtain ⟨i,j,z,hi,hj,hz,rfl⟩ := addr_cases V.rows hx
  obtain ⟨a,ha,rfl,hta⟩ := V.cover (leftTape w l t) i hi
  obtain ⟨b,hb,rfl,htb⟩ := V.cover (rightTape w l t a.row) j hj
  have ht : Holds t (bothTags w l a b) := holds_both.mpr ⟨hta,htb⟩
  cases z with
  | zero => exact ⟨_,mem_extend_terminal ha hb,rfl,ht⟩
  | succ d => exact ⟨_,mem_extend_ordinary ha hb (d := d) (Nat.lt_of_succ_lt_succ hz)
      (t (addr w l a.row b.row (d+1))),rfl,holds_ordinary.mpr ⟨rfl,ht⟩⟩

theorem lift_live (ha : a ∈ T) (ht : Holds t (bothTags w l a b))
    (left : Bool) (j : ℕ) (h : Live T (fun x => t (liftIndex w l a.row left x)) j) :
    Live (extend w D l M put T) t (liftIndex D (2*l) a.wire left j) := by
  obtain ⟨p,hp,rfl,htp⟩ := h
  cases left with
  | true =>
    obtain ⟨q,hq,hzq,htq⟩ := V.zero (rightTape w l t p.row)
    refine ⟨_,mem_extend_terminal hp hq,?_,holds_both.mpr ⟨htp,htq⟩⟩
    change addr D (2*l) p.wire q.wire 0 = addr D (2*l) p.wire 0 0
    rw [hzq]
  | false => exact ⟨_,mem_extend_terminal ha hp,rfl,holds_both.mpr ⟨(holds_both.mp ht).1,htp⟩⟩

theorem lift_correct (ha : a ∈ T) (hb : b ∈ T) (hd : d < 2*l)
    (ht : Holds t (bothTags w l a b)) (left : Bool) (bit : Bool) :
    Correct (extend w D l M put T) t (addr D (2*l) a.wire b.wire (digit d bit))
      (put (f (fun x => t (liftIndex w l a.row left x)) (if left then a.row else b.row)) bit)
      ((if left then a.alts else b.alts).map (liftAlt w D l put a left bit)) := by
  have h : Correct T (fun x => t (liftIndex w l a.row left x))
      (if left then a.wire else b.wire)
      (f (fun x => t (liftIndex w l a.row left x)) (if left then a.row else b.row))
      (if left then a.alts else b.alts) := by
    cases left
    · exact V.correct _ b hb (holds_both.mp ht).2
    · exact V.correct _ a ha (holds_both.mp ht).1
  constructor
  · obtain ⟨o,ho,ht'⟩ := h.select
    exact ⟨_,List.mem_map.mpr ⟨o,ho,rfl⟩,holds_lift.mpr ht'⟩
  · intro o ho
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
    intro hq
    obtain ⟨es,hp'⟩ := h.hit _ hp (holds_lift.mp hq)
    refine ⟨congrArg (fun x => put x bit) es,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    obtain ⟨hlt,hlive⟩ := hp' j hj
    refine ⟨?_,V.lift_live ha ht left j hlive⟩
    cases left
    · exact addr_incr_right hlt (digit_lt hd bit)
    · exact addr_incr_left hlt (V.bounds b hb).2 (digit_lt hd bit)
  · intro o ho
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
    intro ne
    obtain ⟨j,hj,hlive⟩ := h.miss _ hp (fun he => ne (congrArg (fun x => put x bit) he))
    exact ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,V.lift_live ha ht left j hlive⟩

theorem ordinary_correct (ha : a ∈ T) (hb : b ∈ T) (hd : d < 2*l)
    (h : Holds t (ordinary w D l put a b d bit).tag) :
    let e := ordinary w D l put a b d bit
    Correct (extend w D l M put T) t e.wire (grow w l put f t e.row) e.alts := by
  obtain ⟨eh,ht⟩ := holds_ordinary.mp h
  simp only [Entry.wire, Entry.row, Entry.alts, ordinary,
    grow_ordinary (V.bounds _ hb).1 hd, eh]
  by_cases hleft : d < l
  · simp only [hleft,decide_true,ite_true]
    exact V.lift_correct ha hb hd ht true bit
  · simp only [hleft,decide_false,ite_false,Bool.false_eq_true]
    exact V.lift_correct ha hb hd ht false bit

end Valid

private theorem xor_agree (r s x y : Bool)
    (h : (r = x ∧ s = y) ∨ (r ≠ x ∧ s ≠ y)) : (r ^^ s) = (x ^^ y) := by
  revert h r s x y
  decide

private theorem xor_same {r s x y : ℕ} (hr : r < 2^l) (hs : s < 2^l)
    (hx : x < 2^l) (hy : y < 2^l)
    (h : (∀ d < 2*l, maskBit l r s d = maskBit l x y d) ∨
      (∀ d < 2*l, maskBit l r s d ≠ maskBit l x y d)) :
    r ^^^ s = x ^^^ y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < l
  · rw [Nat.testBit_xor,Nat.testBit_xor]
    apply xor_agree
    have hn : ¬l + i < l := by omega
    rcases h with h|h
    · left
      simpa only [maskBit, hi, hn, ite_true, ite_false, Nat.add_sub_cancel_left] using
        And.intro (h i (by omega)) (h (l+i) (by omega))
    · right
      simpa only [maskBit, hi, hn, ite_true, ite_false, Nat.add_sub_cancel_left] using
        And.intro (h i (by omega)) (h (l+i) (by omega))
  · have he := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow hr hs).trans_le he),
      Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow hx hy).trans_le he)]

private theorem sourceBit (w l i j : ℕ) (t : Tape) (d : ℕ) (hd : d < 2*l) :
    t (addr w l i j (d+1)) = maskBit l (value (leftMask w l t i j))
      (value (rightMask w l t i j)) d := by
  unfold maskBit
  split
  · next h => exact (value_bit (leftMask w l t i j) ⟨d,h⟩).symm
  · have e := (value_bit (rightMask w l t i j) ⟨d-l,by omega⟩).symm
    simp only [rightMask, show l + (d-l) = d by omega] at e
    exact e

theorem terminal_correct (ha : a ∈ T) (hb : b ∈ T) (hj : b.row < w)
    (ht : Holds t (bothTags w l a b)) :
    let e := terminal w D l (2^l) a b
    Correct (extend w D l (2^l) put T) t e.wire (grow w l put f t e.row) e.alts := by
  let R := leftMask w l t a.row b.row
  let S := rightMask w l t a.row b.row
  let B := fun d => maskBit l (value R) (value S) d
  have hB : ∀ d < 2*l, t (addr w l a.row b.row (d+1)) = B d := sourceBit _ _ _ _ _
  have hLive (d : ℕ) (hd : d < 2*l) (c : Bool) (hc : B d = c) :
      Live (extend w D l (2^l) put T) t (addr D (2*l) a.wire b.wire (digit d c)) :=
    ⟨_,mem_extend_ordinary ha hb hd c,rfl,holds_ordinary.mpr ⟨(hB _ hd).trans hc,ht⟩⟩
  have hs : grow w l put f t (terminal w D l (2^l) a b).row = value R ^^^ value S :=
    (grow_zero hj).trans (value_mask _ _)
  dsimp only
  rw [hs]
  constructor
  · refine ⟨_,mem_terminal.mpr ⟨_,value_lt R,_,value_lt S,rfl⟩,holds_terminalAlt.mpr hB⟩
  · intro o ho
    obtain ⟨r,hr,s,hs,rfl⟩ := mem_terminal.mp ho
    intro hc
    have hmatch (d : ℕ) (hd : d < 2*l) : B d = maskBit l r s d :=
      (hB d hd).symm.trans (holds_terminalAlt.mp hc d hd)
    refine ⟨xor_same hr hs (value_lt R) (value_lt S) (.inl (fun d hd => (hmatch d hd).symm)),?_⟩
    intro j hj
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hj
    have hd' := List.mem_range.mp hd
    exact ⟨Nat.add_lt_add_left (Nat.succ_pos _) _, hLive d hd' _ (hmatch _ hd')⟩
  · intro o ho
    obtain ⟨r,hr,s,hs,rfl⟩ := mem_terminal.mp ho
    intro ne
    by_contra h
    apply ne
    apply xor_same hr hs (value_lt R) (value_lt S)
    right
    intro d hd he
    exact h ⟨_,List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩,hLive _ hd _ he.symm⟩

theorem Valid.extend (V : Valid w D f T) (l : ℕ) (put : Attach) :
    Valid (spanSize w l) (spanSize D (2*l)) (grow w l put f)
      (Separator.extend w D l (2^l) put T) := by
  have hw := V.rows
  have hD := V.wires
  refine ⟨by unfold spanSize radix; positivity, by unfold spanSize radix; positivity,
    ?_,fun _ he _ he' => V.extend_unique he he', V.extend_zero, V.extend_cover,?_⟩
  · intro e he
    obtain ⟨a,ha,b,hb,he⟩ := mem_extend.mp he
    exact block_bound (V.bounds _ ha).1 (V.bounds _ hb).1 (V.bounds _ ha).2 (V.bounds _ hb).2 he
  · intro t e he ht
    obtain ⟨a,ha,b,hb,he⟩ := mem_extend.mp he
    rcases mem_block.mp he with rfl | ⟨d,hd,c,rfl⟩
    · exact terminal_correct ha hb (V.bounds _ hb).1 ht
    · exact V.ordinary_correct ha hb hd ht

theorem validTrivial : Valid 1 1 trivialSource trivialTable := by
  have ht (t : Tape) : Holds t [] := by simp [Holds]
  refine ⟨by decide,by decide,?_,?_,fun t => ⟨trivialEntry,by simp [trivialTable],rfl,ht t⟩,
    ?_,?_⟩
  · simp [trivialTable,trivialEntry,Entry.wire,Entry.row]
  · simp [trivialTable]
  · intro t i hi
    exact ⟨trivialEntry,by simp [trivialTable],show 0 = i by omega,ht t⟩
  · intro t e he _
    obtain rfl : e = trivialEntry := List.mem_singleton.mp he
    constructor <;> simp [trivialEntry,Entry.alts,Alt.sym,Alt.tests,Alt.refs,
      trivialSource,Holds]

theorem validTable (a k : ℕ) :
    Valid (width a k) (wireCount a k) (source a k) (table a k) := by
  induction k with
  | zero =>
    simpa only [width,wireCount,source,table,spanSize,one_mul,radix] using
      validTrivial.extend (2*a) (putBase (2^(2*a)))
  | succ k ih =>
    rw [width, sq, wireCount, source, table]
    exact ih.extend (letters a k+2) putStep

end SSOWF.Separator
