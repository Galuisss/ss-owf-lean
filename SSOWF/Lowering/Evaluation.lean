import SSOWF.Lowering.Instructions

/-! The token count bounds the stack. Reading a tree in reverse prefix order leaves
one result above the original stack. Reading the whole layer leaves its results in
their original order. -/

namespace SSOWF.Lowering
open Binary (Tree)
open Tree (Token)
open MonotoneCircuit Turing.MultiTapeTM

def program (L : Binary.Layer) : List Token := (L.map Tree.code).flatten.reverse

def lowerLayer (M : ℕ) (L : Binary.Layer) : Code :=
  (program L).map (line M) ++ [move M 0 1]

def capacity (C : Binary.Code) := (Binary.encCode C).length

def compile (C : Binary.Code) : Code := C.flatMap (lowerLayer (capacity C))

theorem run_tree (x prev s : Word) (t : Tree) :
    t.code.reverse.foldl (exec x prev) s = Tree.eval x prev t :: s := by
  induction t generalizing s with
  | lit b => rfl
  | src p i => rfl
  | gate c l r hl hr =>
    simp only [Tree.code,List.reverse_cons,List.reverse_append,List.foldl_append,hr,hl,
      List.foldl_cons,List.foldl_nil]
    cases c <;> rfl

theorem run_layer (x prev s : Word) (L : Binary.Layer) :
    (program L).foldl (exec x prev) s = Binary.step x prev L ++ s := by
  induction L generalizing s with
  | nil => rfl
  | cons t L ih =>
    simp only [program,List.map_cons,List.flatten_cons,List.reverse_append,List.foldl_append,
      run_tree]
    exact congrArg (Tree.eval x prev t :: ·) (ih s)

theorem fits {C : Binary.Code} {L : Binary.Layer} (hL : L ∈ C) :
    L.length ≤ capacity C ∧ (program L).length ≤ capacity C := by
  have h := SizedListEncoding.length_elem_le (encA := Binary.encLayer)
    (encL := Binary.encCode) C L hL
  refine ⟨(length_le_length_encList Tree.enc L).trans h,?_⟩
  rw [program,List.length_reverse]
  exact (length_le_length_encList Tree.encToken _).trans
    ((length_encList_flatten_le Tree.encToken _).trans
      ((length_encList_map_le Tree.enc (encList Tree.encToken) (fun _ _ => le_rfl)).trans h))

variable {M : ℕ} {prev s : Word} {a : List ℕ}

theorem Link.run (h : Link prev s a) (x : Word) (ts : List Token)
    (hp : prev.length ≤ M) (hs : s.length + ts.length ≤ M) :
    Link prev (ts.foldl (exec x prev) s) ((ts.map (Lowering.line M)).foldl (MonotoneCircuit.step x) a) := by
  induction ts generalizing s a with
  | nil => exact h
  | cons t ts ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    have hm : s.length + (ts.length + 1) ≤ M := hs
    refine ih (h.line hp (by omega) x t) ?_
    simp only [exec,List.length_cons,List.length_drop]
    omega

theorem Link.layer (h : Link prev [] a) (x : Word) (L : Binary.Layer)
    (hp : prev.length ≤ M) (hl : L.length ≤ M ∧ (program L).length ≤ M) :
    Link (Binary.step x prev L) [] ((lowerLayer M L).foldl (MonotoneCircuit.step x) a) := by
  have he := h.run x (program L) hp (by simpa using hl.2)
  rw [run_layer,List.append_nil] at he
  rw [lowerLayer,List.foldl_append,List.foldl_cons,List.foldl_nil]
  exact he.finish (by simpa [Binary.step] using hl.1) x

theorem run_code (C : Binary.Code) (x : Word)
    (hM : ∀ L ∈ C, L.length ≤ M ∧ (program L).length ≤ M) :
    Link (C.foldl (Binary.step x) []) []
        ((C.flatMap (lowerLayer M)).foldl (MonotoneCircuit.step x) []) ∧
      (C.foldl (Binary.step x) []).length ≤ M := by
  induction C using List.reverseRecOn with
  | nil => exact ⟨⟨fun _ => by simp,fun _ => by simp⟩,Nat.zero_le _⟩
  | append_singleton C L ih =>
    obtain ⟨h,hp⟩ := ih (fun K hk => hM K (List.mem_append_left _ hk))
    have hl := hM L (by simp)
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact ⟨h.layer x L hp hl, by simpa [Binary.step] using hl.1⟩

theorem compile_eval (C : Binary.Code) (x : Word) :
    MonotoneCircuit.eval (compile C) x = Binary.eval C x := by
  rw [Bool.eq_iff_iff,MonotoneCircuit.eval_true]
  exact (run_code C x (M := capacity C) (fun _ h => fits h)).1.even 0

end SSOWF.Lowering
