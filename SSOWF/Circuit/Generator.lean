import SSOWF.Circuit.Efficient

noncomputable section
namespace SSOWF.Separator
open Secrets Turing.MultiTapeTM MonotoneCircuit

namespace Generator

abbrev Pair := (Stage × Entry) × Entry
abbrev encPair : Pair ↪ List Bool := encProd (encProd encStage encEntry) encEntry

def joinSym (base : Bool) (M : ℕ) : Attach := fun x bit =>
  if base then putBase M x bit else putStep x bit

def last (p : Pair) : Entry :=
  let S := p.1.1
  terminal S.rows S.wires S.bits S.alph p.1.2 p.2

def other (base bit : Bool) (p : Pair × ℕ) : Entry :=
  let S := p.1.1.1
  ordinary S.rows S.wires S.bits (joinSym base S.alph) p.1.1.2 p.1.2 p.2 bit

def block (base : Bool) (p : Pair) : Table :=
  last p :: (List.range (2*p.1.1.bits)).flatMap fun d =>
    [other base false (p,d),other base true (p,d)]

def next (base : Bool) (S : Stage) : Table :=
  S.entries.flatMap fun a => S.entries.flatMap fun b => block base ((S,a),b)

abbrev AltArgs := (Pair × ℕ) × ℕ
abbrev encArgs := encProd (encProd encPair encUnary) encUnary

def optionAt (p : AltArgs) : Alt :=
  let S := p.1.1.1.1
  terminalAlt S.rows S.wires S.bits p.1.1.1.2 p.1.1.2 p.1.2 p.2

@[fun_prop] theorem maskBit_time {α : Type} {input : α ↪ List Bool} {l r s d : α → ℕ}
    (hl : ComputableInPolyTime l input encUnary)
    (hr : ComputableInPolyTime r input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hd : ComputableInPolyTime d input encUnary) :
    ComputableInPolyTime (fun a => maskBit (l a) (r a) (s a) (d a)) input encBool := by
  polytime [maskBit]

theorem option_time : ComputableInPolyTime optionAt encArgs encAlt := by
  unfold optionAt terminalAlt
  apply ComputableInPolyTime.prod
  · polytime [encArgs]
  apply ComputableInPolyTime.prod
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · polytime [Stage.bits,encArgs,encPair,encStage]
    · polytime [addr,radix,pack,Entry.row,Stage.rows,Stage.bits,encArgs,encPair,encStage,
        encEntry,encTag]
  · apply ComputableInPolyTime.mapWithInput (encA := encUnary)
    · polytime [Stage.bits,encArgs,encPair,encStage]
    · unfold addr digit radix pack Entry.wire Stage.wires Stage.bits encArgs encPair encStage encEntry
      apply ComputableInPolyTime.unary_add'
      · polytime
      apply ComputableInPolyTime.unary_add' _ (ComputableInPolyTime.const 1)
      apply ComputableInPolyTime.unary_add'
      · polytime
      exact ComputableInPolyTime.bool_toUnary.comp
        (maskBit_time (by polytime) (by polytime) (by polytime) (by polytime))

theorem last_time : ComputableInPolyTime last encPair encEntry := by
  unfold last terminal
  apply ComputableInPolyTime.prod
  · polytime [addr,radix,pack,Entry.row,Entry.wire,Stage.rows,Stage.wires,Stage.bits,
      encPair,encStage,encTable,encEntry,encAlt,encTag]
  apply ComputableInPolyTime.prod
  · polytime [bothTags,liftTag,liftIndex,addr,radix,pack,Entry.row,Entry.tag,
      Stage.rows,Stage.bits,encPair,encStage,encTable,encEntry,encAlt,encTag]
  apply ComputableInPolyTime.flatMapWithInput (encA := encUnary)
  · polytime [Stage.alph,encPair,encStage]
  apply ComputableInPolyTime.mapWithInput (encA := encUnary)
  · polytime [Stage.alph,encPair,encStage]
  exact option_time

theorem other_time (base bit : Bool) :
    ComputableInPolyTime (other base bit) (encProd encPair encUnary) encEntry := by
  polytime [other,ordinary,bothTags,liftAlt,liftTag,liftIndex,addr,digit,joinSym,putBase,putStep,
    radix,pack,Entry.row,Entry.wire,Entry.tag,Entry.alts,Alt.sym,Alt.tests,Alt.refs,
    Stage.rows,Stage.wires,Stage.bits,Stage.alph,encPair,encStage,encTable,encEntry,encAlt,encTag]

open ComputableInPolyTime

theorem block_time (base : Bool) :
    ComputableInPolyTime (block base) encPair encTable := by
  unfold block
  apply cons' last_time
  apply flatMapWithInput (encA := encUnary)
  · polytime [Stage.bits,encPair,encStage]
  exact cons' (other_time base false) (cons' (other_time base true) (const []))

theorem next_time (base : Bool) : ComputableInPolyTime (next base) encStage encTable := by
  unfold next
  apply flatMapWithInput (encA := encEntry)
  · exact snd _ _
  apply flatMapWithInput (encA := encEntry)
  · exact (fst encStage encEntry).snd'
  exact block_time base

end Generator

open ComputableInPolyTime

theorem initial_time : ComputableInPolyTime initial (encProd encUnary encUnary) encStage := by
  have h : ComputableInPolyTime
      (fun p : ℕ × ℕ => (((1,1),2*p.1,p.2),trivialTable))
      (encProd encUnary encUnary) encStage := by
    polytime [encStage]
  exact ComputableInPolyTime.prod
    (show ComputableInPolyTime
      (fun p : ℕ × ℕ => ((radix (2*p.1),radix (2*(2*p.1))),2*p.1,p.2))
      (encProd encUnary encUnary) _ from by polytime [radix])
    ((Generator.next_time true).comp h)

theorem advance_time : ComputableInPolyTime advance encStage encStage := by
  have h : ComputableInPolyTime
      (fun S : Stage => (((S.rows,S.wires),S.bits+2,S.alph*4),S.entries)) encStage encStage := by
    polytime [Stage.rows,Stage.wires,Stage.bits,Stage.alph,Stage.entries,encStage]
  have hc : ComputableInPolyTime
      (fun S : Stage => ((spanSize S.rows (S.bits+2),spanSize S.wires (2*(S.bits+2))),
        S.bits+2,S.alph*4)) encStage
      (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) := by
    polytime [Stage.rows,Stage.wires,Stage.bits,Stage.alph,spanSize,radix,encStage]
  exact hc.prod ((Generator.next_time false).comp h)

theorem load_time : ComputableInPolyTime load encUnary encStage := by
  have h := ComputableInPolyTime.iterate paramK_time
    (initial_time.comp (paramA_time.prod initial_alphabet_time)) advance_time
    Storage.polynomial (by
      intro n j hj
      simp only [Function.comp_apply,iterate_stage]
      exact Storage.intermediate hj)
  unfold load
  simpa only [Function.comp_apply,iterate_stage] using h

theorem generate_time : ComputableInPolyTime generate encUnary encCode :=
  ite' ready_time (compiled_time.comp load_time) (const [[(0,[0],[])]])

theorem draw_time (negative : Bool) :
    ComputableInPolyTime (draw negative) (encProd encUnary encBits) encBits := by
  have h := fst (encProd encUnary encBits) encUnary
  have i := snd (encProd encUnary encBits) encUnary
  have hs := selected_time.comp (((load_time.comp h.fst').prod h.snd').prod i)
  exact mapToBitsWithInput (unary_range' (fst encUnary encBits))
    (bool_xor.comp ((const negative).prod (ite' (ready_time.comp h.fst') hs (const true))))

end SSOWF.Separator
