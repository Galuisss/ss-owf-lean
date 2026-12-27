import SSOWF.Shallow.Schedule
import SSOWF.Linear

/-! The inner circuit uses the shorter of the full unrolling and the available rounds.
The word map and the tape bijection apply unchanged at the chosen level. -/

namespace SSOWF.Shallow
open Separator Secrets MonotoneCircuit Turing.MultiTapeTM

def core (g : ℕ → ℕ) (n : ℕ) :=
  compile (plan g n).alph (rounds g n) (plan g n).entries

def coins (g : ℕ → ℕ) (n : ℕ) := (plan g n).rows - 1

def innerPos (g : ℕ → ℕ) (n : ℕ) (s : Bits (coins g n)) : Finset (Fin (Linear.size n)) :=
  positive (Linear.size n) (plan g n).alph (plan g n).entries (List.ofFn s)

variable {g : ℕ → ℕ}

theorem core_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (core g) encUnary encCode := by
  have h := plan_time hg
  exact compiled_time.comp
    (((h.fst'.fst'.fst'.prod (rounds_time hg)).prod h.fst'.snd').prod h.snd')

theorem coins_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (coins g) encUnary encUnary :=
  ComputableInPolyTime.unary_sub' (plan_time hg).fst'.fst'.fst' (ComputableInPolyTime.const 1)

theorem core_length (g : ℕ → ℕ) (n : ℕ) : (core g n).length ≤ g n + 2 := by
  rw [core,compile,List.length_replicate]
  exact min_le_right ..

theorem core_eq (g : ℕ → ℕ) (n : ℕ) (x : List Bool) :
    eval (core g n) x =
      eval (compile (plan g n).alph (plan g n).wires (plan g n).entries) x :=
  (ranking (base n) (level g n)).shorten (height_le g n) _ _ x

theorem core_reads (g : ℕ → ℕ) (n : ℕ) : Linear.Reads (Linear.size n) (core g n) := by
  have V := validTable (base n) (level g n)
  have H := compactTable (base n) (level g n)
  intro L hL r hr i hi
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp hL
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
  obtain rfl := List.mem_singleton.mp hi
  exact (pack_lt (V.bounds e he).1 ((H.bound e he).2.2 o ho).1).trans_le (fits g n)

theorem core_separates (g : ℕ → ℕ) (n : ℕ) (s : Bits (coins g n)) :
    eval (core g n) (coalitionBits (innerPos g n s)) = true ∧
    eval (core g n) (coalitionBits (innerPos g n s)ᶜ) = false := by
  rw [core_eq,core_eq]
  exact (familyRep (base n) (level g n)).separates (validTable _ _) s (fits g n)

theorem core_gates (g : ℕ → ℕ) (n : ℕ) :
    gateCount (core g n) ≤ 2 * (Linear.size n)^5 := by
  have h := (compactTable (base n) (level g n)).gates (by positivity) (fits g n)
  apply le_trans _ h
  simp only [gateCount,core,compile,List.map_replicate,List.sum_replicate,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (min_le_left ..)

end SSOWF.Shallow
