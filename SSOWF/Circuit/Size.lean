import SSOWF.Circuit.Invariants
import Words.Parameters

/-! Bounds for intermediate tables. The number of tagged rows is at most the square
of the untagged width. Each tagged row carries at most a squared alphabet of alternatives,
and every list of tests or predecessor labels has length below the width. -/

namespace SSOWF.Separator
open Secrets

def TagBound (w : ℕ) (xs : Tag) := xs.length < w ∧ ∀ p ∈ xs, p.1 < w

def AltBound (w D M : ℕ) (o : Alt) :=
  o.sym < M ∧ TagBound w o.tests ∧ o.refs.length < w ∧ ∀ i ∈ o.refs, i < D

def EntryBound (w D M : ℕ) (a : Entry) :=
  TagBound w a.tag ∧ a.alts.length ≤ M*M ∧ ∀ o ∈ a.alts, AltBound w D M o

structure Compact (w D M : ℕ) (T : Table) : Prop where
  wires : D ≤ w*w
  entries : T.length = D
  bound : ∀ a ∈ T, EntryBound w D M a

variable {w D l M d : ℕ} {a b e : Entry} {put : Attach} {T : Table}
  {f : Source} {bit : Bool}

theorem le_spanSize (w l : ℕ) : w ≤ spanSize w l := by
  by_cases h : w = 0
  · simp [h]
  · exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h)).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem maskLength_lt (hw : 0 < w) (l : ℕ) : 2*l < spanSize w l :=
  Nat.le_mul_of_pos_left (radix l) (Nat.mul_pos hw hw)

private theorem spanSize_bound (h : D ≤ w*w) (l : ℕ) :
    spanSize D (2*l) ≤ spanSize w l * spanSize w l := by
  have hh : radix (2*l) ≤ radix l * radix l := by unfold radix; nlinarith
  exact (Nat.mul_le_mul (Nat.mul_le_mul h h) hh).trans (le_of_eq (by unfold spanSize; ring))

private theorem length_flatMap_const {α β : Type} {L : List α} {g : α → List β}
    {n : ℕ} (h : ∀ x, (g x).length = n) : (L.flatMap g).length = L.length * n := by
  induction L with
  | nil => simp
  | cons a L ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons,
      Nat.succ_mul,add_comm]

private theorem length_block (w D l M : ℕ) (put : Attach) (a b : Entry) :
    (blockTable w D l M put a b).length = radix (2*l) := by
  rw [blockTable,List.length_cons,length_flatMap_const (n := 2) (fun _ => rfl),
    List.length_range,radix]
  omega

theorem length_extend (h : T.length = D) :
    (extend w D l M put T).length = spanSize D (2*l) := by
  unfold extend
  rw [length_flatMap_const (n := D*radix (2*l)) _,h,spanSize,Nat.mul_assoc]
  intro a
  rw [length_flatMap_const (length_block w D l M put a),h]

private theorem lift_index_lt {i p : ℕ} (hi : i < w) (hp : p < w) (l : ℕ) (left : Bool) :
    liftIndex w l i left p < spanSize w l := by
  cases left
  · exact addr_lt hi hp (Nat.succ_pos _)
  · exact addr_lt hp (Nat.zero_lt_of_lt hi) (Nat.succ_pos _)

private theorem lift_tag_lt {i : ℕ} {xs : Tag} (hi : i < w) (h : TagBound w xs)
    (l : ℕ) (left : Bool) : TagBound (spanSize w l) (liftTag w l i left xs) := by
  constructor
  · simpa only [liftTag,List.length_map] using h.1.trans_le (le_spanSize w l)
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact lift_index_lt hi (h.2 _ hq) _ _

private theorem both_tag_lt (hi : a.row < w) (ha : TagBound w a.tag)
    (hb : TagBound w b.tag) (l : ℕ) : TagBound (spanSize w l) (bothTags w l a b) := by
  constructor
  · simp only [bothTags,List.length_append,liftTag,List.length_map]
    apply lt_of_lt_of_le (b := w*w) _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    nlinarith [ha.1,hb.1]
  · intro p hp
    exact (List.mem_append.mp hp).elim ((lift_tag_lt hi ha l true).2 p)
      ((lift_tag_lt hi hb l false).2 p)

namespace Compact

variable (H : Compact w D M T) (V : Valid w D f T)
include H V

private theorem terminal_bound (ha : a ∈ T) (hb : b ∈ T) (l : ℕ) :
    EntryBound (spanSize w l) (spanSize D (2*l)) (2^l) (terminal w D l (2^l) a b) := by
  obtain ⟨hi,hi'⟩ := V.bounds a ha
  obtain ⟨hj,hj'⟩ := V.bounds b hb
  refine ⟨both_tag_lt hi (H.bound a ha).1 (H.bound b hb).1 _,?_,?_⟩
  · simp only [Entry.alts,terminal]
    rw [length_flatMap_const (n := 2^l) (fun _ => by rw [List.length_map,List.length_range]),
      List.length_range]
  · intro o ho
    obtain ⟨r,hr,s,hs,rfl⟩ := mem_terminal.mp ho
    refine ⟨Nat.xor_lt_two_pow hr hs,⟨?_,?_⟩,?_,?_⟩
    · simpa only [Alt.tests,terminalAlt,List.length_map,List.length_range] using maskLength_lt V.rows l
    · intro p hp
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      exact addr_lt hi hj (Nat.succ_lt_succ (List.mem_range.mp hd))
    · simpa only [Alt.refs,terminalAlt,List.length_map,List.length_range] using maskLength_lt V.rows l
    · intro p hp
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hp
      exact addr_lt hi' hj' (digit_lt (List.mem_range.mp hd) _)

private theorem ordinary_bound (ha : a ∈ T) (hb : b ∈ T) (hd : d < 2*l) (bit : Bool)
    (hm : M ≤ 2^l) (hp : ∀ x < M, ∀ b, put x b < 2^l) :
    EntryBound (spanSize w l) (spanSize D (2*l)) (2^l) (ordinary w D l put a b d bit) := by
  obtain ⟨hi,hi'⟩ := V.bounds a ha
  have hj := (V.bounds b hb).1
  have ha' := H.bound _ ha
  have hb' := H.bound _ hb
  have hboth := both_tag_lt hi ha'.1 hb'.1 l
  let os := if decide (d < l) then a.alts else b.alts
  have hos : os.length ≤ M*M ∧ ∀ o ∈ os, AltBound w D M o := by
    dsimp [os]
    split
    · exact ha'.2
    · exact hb'.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · simp only [Entry.tag,ordinary,List.length_cons,bothTags,List.length_append,liftTag,List.length_map]
    have hf : 2 ≤ radix l := by unfold radix; omega
    have hw := Nat.mul_le_mul_left (w*w) hf
    unfold spanSize
    nlinarith [ha'.1.1,hb'.1.1]
  · intro p h
    rcases List.mem_cons.mp h with rfl|h'
    · exact addr_lt hi hj (Nat.succ_lt_succ hd)
    · exact hboth.2 _ h'
  · simp only [Entry.alts,ordinary,List.length_map]
    exact hos.1.trans (Nat.mul_le_mul hm hm)
  · intro o ho
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ho
    obtain ⟨hs,ht,hl,hr⟩ := hos.2 _ hq
    refine ⟨hp _ hs bit,lift_tag_lt hi ht _ _,?_,?_⟩
    · simpa only [Alt.refs,liftAlt,List.length_map] using hl.trans_le (le_spanSize w l)
    · intro p h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact lift_index_lt hi' (hr i hi) _ _

theorem extend (hm : M ≤ 2^l) (hp : ∀ x < M, ∀ b, put x b < 2^l) :
    Compact (spanSize w l) (spanSize D (2*l)) (2^l)
      (Separator.extend w D l (2^l) put T) := by
  refine ⟨spanSize_bound H.wires _, length_extend H.entries,?_⟩
  intro e he
  obtain ⟨a,ha,b,hb,he⟩ := mem_extend.mp he
  rcases mem_block.mp he with rfl|⟨d,hd,c,rfl⟩
  · exact H.terminal_bound V ha hb _
  · exact H.ordinary_bound V ha hb hd c hm hp

end Compact

theorem compactTrivial : Compact 1 1 1 trivialTable := by
  refine ⟨by decide,rfl,?_⟩
  simp [trivialTable,trivialEntry,EntryBound,Entry.tag,Entry.alts,AltBound,Alt.sym,Alt.refs,
    Alt.tests,TagBound]

theorem compactTable (a k : ℕ) :
    Compact (width a k) (wireCount a k) (2^letters a k) (table a k) := by
  induction k with
  | zero =>
    have hc := compactTrivial.extend (l := 2*a) (put := putBase (2^(2*a))) validTrivial
      (show 1 ≤ 2^(2*a) from Nat.one_le_pow _ _ (by decide)) (by
        intro x _ b
        have : 0 < 2^(2*a) := by positivity
        unfold putBase
        split <;> omega)
    simpa only [width,letters,mul_zero,add_zero,wireCount,table,spanSize,one_mul,radix] using hc
  | succ k ih =>
    rw [width,sq,wireCount,letters_succ,table]
    refine ih.extend (validTable a k) (Nat.pow_le_pow_right (by decide) (by unfold letters; omega)) ?_
    intro x hx b
    rw [pow_add]
    exact pack_lt hx (show 2*b.toNat < 4 by have := b.toNat_lt; omega)

end SSOWF.Separator
