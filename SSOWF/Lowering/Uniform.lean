import SSOWF.Lowering.Evaluation

/-! The tree encoding is its framed token sequence. The compiler reads that sequence
directly and writes the entire list of copy and stack instructions in polynomial time. -/

namespace SSOWF.Lowering
open Binary (Tree)
open MonotoneCircuit Turing.MultiTapeTM ComputableInPolyTime

theorem code_time : ComputableInPolyTime Tree.code Tree.enc (encList Tree.encToken) :=
  .of_eq fun _ => rfl

theorem program_time :
    ComputableInPolyTime program Binary.encLayer (encList Tree.encToken) :=
  (listReverse Tree.encToken).comp ((flatten Tree.encToken).comp (map code_time))

theorem line_time :
    ComputableInPolyTime (fun p : ℕ × Tree.Token => line p.1 p.2)
      (encProd encUnary Tree.encToken) encLayer := by
  polytime [line,move,arity,top,Tree.encToken,encLayer,encRule]

theorem layer_time :
    ComputableInPolyTime (fun p : ℕ × Binary.Layer => lowerLayer p.1 p.2)
      (encProd encUnary Binary.encLayer) encCode := by
  unfold lowerLayer
  apply listAppend'
  · exact mapWith line_time (fst encUnary Binary.encLayer)
      (program_time.comp (snd encUnary Binary.encLayer))
  · polytime [move,encLayer,encRule]

theorem compile_time : ComputableInPolyTime compile Binary.encCode encCode :=
  flatMapWith layer_time (encoding_length Binary.encCode) id'

end SSOWF.Lowering
