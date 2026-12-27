import SSOWF.Circuit.Generator
import SSOWF.Circuit.Gates

/-! A single P-uniform polynomial-size monotone circuit family, with polynomial-time
sampling of authorized words and their unauthorized complements. -/

namespace SSOWF
open Turing.MultiTapeTM Secrets Separator

theorem witness_isMP : IsMP witness := ⟨Separator.generate,generate_time,fun _ _ => Iff.rfl⟩

theorem seedLen_polyTime : ComputableInPolyTime seedLen encUnary encUnary :=
  ComputableInPolyTime.ite' ready_time
    (ComputableInPolyTime.unary_sub' load_time.fst'.fst'.fst' (ComputableInPolyTime.const 1))
    (ComputableInPolyTime.const 0)

theorem samplePos_polyTime :
    ∃ f : ℕ × List Bool → List Bool, ComputableInPolyTime f (encProd encUnary encBits) encBits ∧
      ∀ n (s : Bits (seedLen n)), f (n,List.ofFn s) = coalitionBits (samplePos n s) :=
  ⟨draw false,draw_time false,fun n s => draw_bits false n (List.ofFn s)⟩

theorem sampleNeg_polyTime :
    ∃ f : ℕ × List Bool → List Bool, ComputableInPolyTime f (encProd encUnary encBits) encBits ∧
      ∀ n (s : Bits (seedLen n)), f (n,List.ofFn s) = coalitionBits (sampleNeg n s) :=
  ⟨draw true,draw_time true,fun n s => draw_bits true n (List.ofFn s)⟩

end SSOWF
