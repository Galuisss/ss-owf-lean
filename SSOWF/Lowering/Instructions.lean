import SSOWF.Binary.Tree

/-! A reversed prefix code is a stack program. During execution the even wires store
the previous binary layer and the odd wires hold the stack, with its top at wire one.
One monotone rule layer implements one token. -/

namespace SSOWF.Lowering
open Binary (Tree)
open Tree (Token)
open MonotoneCircuit

def arity (t : Token) : ℕ := if t.1 = 2 then 2 else 0

def value (x prev s : Word) (t : Token) : Bool :=
  if t.1 = 0 then t.2.1
  else if t.1 = 1 then (if t.2.1 then prev else x).getD t.2.2 false
  else if t.2.1 then s.getD 0 false && s.getD 1 false
  else s.getD 0 false || s.getD 1 false

def exec (x prev s : Word) (t : Token) : Word := value x prev s t :: s.drop (arity t)

def move (M dst src : ℕ) : Layer :=
  (List.range M).map fun i => (2*i + dst, [], [2*i + src])

def top (t : Token) : Layer :=
  if t.1 = 0 then (if t.2.1 then [(1,[],[])] else [])
  else if t.1 = 1 then
    (if t.2.1 then [(1,[],[2*t.2.2])] else [(1,[t.2.2],[])])
  else if t.2.1 then [(1,[],[1,3])] else [(1,[],[1]),(1,[],[3])]

def line (M : ℕ) (t : Token) : Layer :=
  move M 0 0 ++ move M 3 (2 * arity t + 1) ++ top t

structure Link (prev s : Word) (a : List ℕ) : Prop where
  even : ∀ i, 2*i ∈ a ↔ prev.getD i false = true
  odd : ∀ i, 2*i+1 ∈ a ↔ s.getD i false = true

variable {prev s x : Word} {a : List ℕ} {M dst src j : ℕ}

theorem mem_move : j ∈ step x a (move M dst src) ↔
    ∃ i < M, 2*i + dst = j ∧ 2*i + src ∈ a := by
  rw [mem_step]
  constructor
  · rintro ⟨r,hr,e,_,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact ⟨i,List.mem_range.mp hi,e,h _ (List.mem_singleton_self _)⟩
  · rintro ⟨i,hi,e,h⟩
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,e,by simp,by simpa⟩

theorem move_at (x : Word) (a : List ℕ) (M dst src j : ℕ) :
    2*j+dst ∈ step x a (move M dst src) ↔ j < M ∧ 2*j+src ∈ a := by
  rw [mem_move]
  exact ⟨by
    rintro ⟨i,hi,e,h⟩
    obtain rfl : i = j := by omega
    exact ⟨hi,h⟩, fun ⟨hj,h⟩ => ⟨j,hj,rfl,h⟩⟩

theorem top_only (t : Token) (h : j ∈ step x a (top t)) : j = 1 := by
  obtain ⟨r,hr,hrj,_⟩ := mem_step.mp h
  subst j
  unfold top at hr
  split_ifs at hr <;> simp at hr <;> grind

theorem line_even (x : Word) (a : List ℕ) (M : ℕ) (t : Token) (i : ℕ) :
    2*i ∈ step x a (line M t) ↔ i < M ∧ 2*i ∈ a := by
  have h₀ := move_at x a M 0 0 i
  have h₁ : 2*i ∉ step x a (move M 3 (2*arity t + 1)) := by
    rw [mem_move]
    rintro ⟨_,_,e,_⟩
    omega
  have h₂ : 2*i ∉ step x a (top t) := fun h => by have := top_only t h; omega
  simp only [line,step,List.filter_append,List.map_append,List.mem_append] at *
  exact ((or_iff_left h₂).trans (or_iff_left h₁)).trans h₀

theorem line_tail (x : Word) (a : List ℕ) (M : ℕ) (t : Token) (i : ℕ) :
    2*(i+1)+1 ∈ step x a (line M t) ↔ i < M ∧ 2*(arity t + i)+1 ∈ a := by
  have h₀ : 2*i+3 ∉ step x a (move M 0 0) := by
    rw [mem_move]
    rintro ⟨_,_,e,_⟩
    omega
  have h₁ := move_at x a M 3 (2*arity t + 1) i
  have h₂ : 2*i+3 ∉ step x a (top t) := fun h => by have := top_only t h; omega
  rw [show 2*(i+1)+1 = 2*i+3 by omega, show 2*(arity t+i)+1 = 2*i+(2*arity t+1) by omega]
  simp only [line,step,List.filter_append,List.map_append,List.mem_append] at *
  exact ((or_iff_left h₂).trans (or_iff_right h₀)).trans h₁

theorem line_top (x : Word) (a : List ℕ) (M : ℕ) (t : Token) :
    1 ∈ step x a (line M t) ↔ 1 ∈ step x a (top t) := by
  have h₀ : 1 ∉ step x a (move M 0 0) := by
    rw [mem_move]
    rintro ⟨_,_,e,_⟩
    omega
  have h₁ : 1 ∉ step x a (move M 3 (2*arity t + 1)) := by
    rw [mem_move]
    rintro ⟨_,_,e,_⟩
    omega
  simp only [line,step,List.filter_append,List.map_append,List.mem_append] at *
  exact or_iff_right (not_or.mpr ⟨h₀,h₁⟩)

theorem Link.value (h : Link prev s a) (t : Token) :
    1 ∈ step x a (top t) ↔ Lowering.value x prev s t = true := by
  have hone : 1 ∈ a ↔ s.getD 0 false = true := h.odd 0
  have hthree : 3 ∈ a ↔ s.getD 1 false = true := h.odd 1
  unfold top Lowering.value
  split_ifs <;> simp [mem_step,hone,hthree,h.even] <;> simp_all

private theorem read_lt {w : Word} (hw : w.length ≤ M) (i : ℕ)
    (hi : w.getD i false = true) : i < M := by
  by_contra hn
  rw [List.getD_eq_default _ _ (hw.trans (not_lt.mp hn))] at hi
  contradiction

theorem Link.line (h : Link prev s a) (hp : prev.length ≤ M) (hs : s.length ≤ M)
    (x : Word) (t : Token) : Link prev (exec x prev s t) (step x a (Lowering.line M t)) := by
  constructor
  · intro i
    rw [line_even,h.even]
    exact and_iff_right_of_imp (read_lt hp i)
  · intro i
    cases i with
    | zero => exact (line_top ..).trans (h.value t)
    | succ i =>
      rw [line_tail,h.odd,exec,List.getD_cons_succ,List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD,List.getElem?_drop]
      refine and_iff_right_of_imp fun hi => ?_
      have := read_lt hs (arity t+i) hi
      omega

theorem Link.finish (h : Link prev s a) (hs : s.length ≤ M) (x : Word) :
    Link s [] (step x a (move M 0 1)) := by
  constructor
  · intro i
    have he := move_at x a M 0 1 i
    exact he.trans ((and_congr_right' (h.odd i)).trans (and_iff_right_of_imp (read_lt hs i)))
  · intro i
    rw [mem_move]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_nil,Option.getD_none,Bool.false_eq_true,iff_false]
    rintro ⟨_,_,e,_⟩
    omega

end SSOWF.Lowering
