import SSOWF.Binary.Uniform

/-! Compile the monotone rule notation into a generation algorithm that explicitly
writes all the binary trees, in prefix order with numbered external references. -/

namespace SSOWF.Binary
open Turing.MultiTapeTM
open MonotoneCircuit (Rule)

def inputs (r : Rule) : List Tree :=
  r.2.1.map (Tree.src false) ++ r.2.2.map (Tree.src true)

def conjunction (r : Rule) := balance true (inputs r)
def group (l : MonotoneCircuit.Layer) (j : ℕ) := l.filter fun r => r.1 == j
def output (l : MonotoneCircuit.Layer) (j : ℕ) := balance false ((group l j).map conjunction)
def capacity (l : MonotoneCircuit.Layer) := (MonotoneCircuit.encLayer l).length + 1
def layer (l : MonotoneCircuit.Layer) : Layer := (List.range (capacity l)).map (output l)
def compile (C : MonotoneCircuit.Code) : Code := C.map layer

lemma capacity_gt {r : Rule} {l : MonotoneCircuit.Layer} (hr : r ∈ l) : r.1 < capacity l := by
  have h := SizedListEncoding.length_elem_le (encA := MonotoneCircuit.encRule)
    (encL := MonotoneCircuit.encLayer) l r hr
  have he : r.1 ≤ (MonotoneCircuit.encRule r).length := by
    simp only [MonotoneCircuit.encRule, length_encProd, encUnary_apply, List.length_replicate]
    omega
  exact Nat.lt_succ_of_le (he.trans h)

lemma conjunction_time : ComputableInPolyTime conjunction MonotoneCircuit.encRule Tree.enc := by
  refine (balance_time true).comp' (g := inputs) ?_
  polytime [inputs, MonotoneCircuit.encRule, encLayer]

lemma output_time : ComputableInPolyTime (fun p : MonotoneCircuit.Layer × ℕ => output p.1 p.2)
    (encProd MonotoneCircuit.encLayer encUnary) Tree.enc := by
  have ht := conjunction_time
  refine (balance_time false).comp' (g := fun p : MonotoneCircuit.Layer × ℕ =>
    (group p.1 p.2).map conjunction) ?_
  polytime [group, encLayer, MonotoneCircuit.encLayer, MonotoneCircuit.encRule]

lemma layer_time : ComputableInPolyTime layer MonotoneCircuit.encLayer encLayer := by
  have he : ComputableInPolyTime (fun l => MonotoneCircuit.encLayer l)
      MonotoneCircuit.encLayer encBits := .of_eq fun _ => rfl
  exact ComputableInPolyTime.mapWithInput (by polytime [capacity]) output_time

theorem compile_time : ComputableInPolyTime compile MonotoneCircuit.encCode encCode := by
  have := layer_time
  polytime [compile, MonotoneCircuit.encCode, encCode]

variable {x prev : Word} {active : List ℕ}

def Links (prev : Word) (active : List ℕ) := ∀ j, prev.getD j false = true ↔ j ∈ active

lemma output_value (hp : Links prev active) (l : MonotoneCircuit.Layer) (j : ℕ) :
    Tree.eval x prev (output l j) = true ↔ j ∈ MonotoneCircuit.step x active l := by
  unfold Links at hp
  simp only [output, eval_balance, value, Bool.false_eq_true, ite_false, List.any_eq_true,
    List.mem_map, group, List.mem_filter, beq_iff_eq, MonotoneCircuit.mem_step]
  simp only [exists_exists_and_eq_and, conjunction, eval_balance, value, ite_true,
    inputs, List.all_append, List.all_eq_true, List.forall_mem_map, Bool.and_eq_true,
    Tree.eval, Bool.false_eq_true, ite_false, hp]
  simp only [and_assoc]

lemma links_step (hp : Links prev active) (l : MonotoneCircuit.Layer) :
    Links (step x prev (layer l)) (MonotoneCircuit.step x active l) := by
  intro j
  by_cases h : j < capacity l
  · unfold step layer
    rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_map, List.getElem_map,
      List.getElem_range, output_value hp]
  · have hm : j ∉ MonotoneCircuit.step x active l := by
      rw [MonotoneCircuit.mem_step]
      rintro ⟨r,hr,rfl,_⟩
      exact h (capacity_gt hr)
    rw [List.getD_eq_default _ _ (by simpa [step,layer] using not_lt.mp h)]
    simp [hm]

theorem compile_eval (C : MonotoneCircuit.Code) (x : Word) :
    eval (compile C) x = MonotoneCircuit.eval C x := by
  have h : Links ((compile C).foldl (step x) []) (C.foldl (MonotoneCircuit.step x) []) := by
    induction C using List.reverseRecOn with
    | nil => simp [compile,Links]
    | append_singleton l a ih =>
      simp only [compile, List.map_append, List.map_singleton, List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      exact links_step ih a
  rw [Bool.eq_iff_iff, MonotoneCircuit.eval_true]
  exact h 0

end SSOWF.Binary
