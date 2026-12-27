import SSOWF.Yao.Compile

/-! Uniform access to all fields of the numbered network. To query an intermediate
wire, evaluate the corresponding prefix followed by one output-copy layer. -/

namespace SSOWF.Yao
open MonotoneCircuit Turing.MultiTapeTM

namespace Numbering

@[fun_prop] theorem stride_comp {α : Type} {e : α ↪ Word} {c : α → Code}
    (hc : ComputableInPolyTime c e encCode) :
    ComputableInPolyTime (fun a => stride (c a)) e encUnary :=
  ComputableInPolyTime.unary_add' ((ComputableInPolyTime.encoding_length _).comp hc)
    (ComputableInPolyTime.const 1)

variable {gen : ℕ → Code} (hg : ComputableInPolyTime gen encUnary encCode)
include hg

theorem nodes_time : ComputableInPolyTime (fun n => nodes n (gen n)) encUnary encUnary := by
  polytime [nodes,wire]

theorem rules_time :
    ComputableInPolyTime (fun n => rules n (gen n)) encUnary (encList encClause) := by
  have hn := nodes_time hg
  unfold rules
  apply ComputableInPolyTime.listAppend'
  · apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
    · polytime
    apply ComputableInPolyTime.mapWithInput (encA := encRule)
    · exact ComputableInPolyTime.listGetDWithInput (hg.comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _) []
    · polytime [translate,wire,encClause,encRule]
  · polytime [wire,encClause]

theorem rule_time : ComputableInPolyTime (fun p : ℕ × ℕ => rule p.1 (gen p.1) p.2)
    (encProd encUnary encUnary) encClause :=
  ComputableInPolyTime.listGetDWithInput ((rules_time hg).comp (ComputableInPolyTime.fst _ _))
    (ComputableInPolyTime.snd _ _) (0,[])

theorem uses_time : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => uses p.1 (gen p.1) p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encUnary)) encBool := by
  have h := rule_time hg
  polytime [uses]

theorem live_time : ComputableInPolyTime (fun p : ℕ × Word × ℕ => live p.1 (gen p.1) p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encUnary)) encBool := by
  unfold live
  apply ComputableInPolyTime.ite_decide
  · polytime
  · polytime
  exact eval_time.comp (g := fun p : ℕ × Word × ℕ =>
    ((gen p.1).take ((p.2.2-p.1)/stride (gen p.1)) ++ [[(0,[],[(p.2.2-p.1)%stride (gen p.1)])]],
      p.2.1)) (by polytime [encCode,encLayer,encRule])

end Numbering

theorem ofMP {G : AccessFamily} (h : IsMP G) : Nonempty (Network G) := by
  obtain ⟨gen,hg,hG⟩ := h
  exact ⟨{
    nodes := fun n => Numbering.nodes n (gen n)
    count := fun n => (Numbering.rules n (gen n)).length
    target := fun n r => (Numbering.rule n (gen n) r).1
    uses := fun n => Numbering.uses n (gen n)
    live := fun n => Numbering.live n (gen n)
    nodes_time := Numbering.nodes_time hg
    count_time := (ComputableInPolyTime.length_list _).comp (Numbering.rules_time hg)
    target_time := (Numbering.rule_time hg).fst'
    uses_time := Numbering.uses_time hg
    live_time := Numbering.live_time hg
    nodes_ge := fun _ => Numbering.wire_ge ..
    target_bounds := fun _ _ hr => by
      have h := Numbering.ordered (Numbering.mem_rule hr)
      exact ⟨h.1,h.2.1⟩
    uses_lt := fun _ _ _ hr _ hu =>
      (Numbering.ordered (Numbering.mem_rule hr)).2.2 _ (Numbering.uses_iff.mp hu)
    live_input := fun n A i => by
      rw [Numbering.live,ite_eq_left i.isLt,coalitionBits_fin]
    live_aux := fun _ A _ hn hi => Numbering.live_aux A hn hi
    live_output := fun n A => (Numbering.live_output ..).trans (hG n A)
  }⟩

end SSOWF.Yao
