import SSOWF.Circuit.Syntax
import CslibFrontier.Tactic.PolyTime

/-! P-uniformity is polynomial-time generation of the complete layered gate list from
the unary input length. Polynomial size follows from the machine's output bound. -/

namespace SSOWF
open Turing.MultiTapeTM

namespace MonotoneCircuit

abbrev encRule : Rule ↪ List Bool :=
  encProd encUnary (encProd (encList encUnary) (encList encUnary))
abbrev encLayer : Layer ↪ List Bool := encList encRule
abbrev encCode : Code ↪ List Bool := encList encLayer

private theorem sum_le_encoding {α : Type} (e : α ↪ List Bool) (f : α → ℕ)
    (h : ∀ a, f a ≤ (e a).length) (l : List α) :
    (l.map f).sum ≤ (encList e l).length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_delimit]
    have := h a
    omega

theorem gateCount_le (C : Code) : gateCount C ≤ (encCode C).length := by
  apply sum_le_encoding encLayer
  intro L
  apply sum_le_encoding encRule
  intro r
  simp only [encRule, length_encProd]
  have := length_le_length_encList encUnary r.2.1
  have := length_le_length_encList encUnary r.2.2
  omega

private theorem step_time :
    ComputableInPolyTime (fun p : (List Bool × List ℕ) × Layer => step p.1.1 p.1.2 p.2)
      (encProd (encProd encBits (encList encUnary)) encLayer) (encList encUnary) := by
  unfold step encLayer encRule
  polytime

private theorem step_size (x : List Bool) (a : List ℕ) (L : Layer) :
    (encList encUnary (step x a L)).length ≤ (encLayer L).length := by
  unfold step
  refine (length_encList_map_le encRule encUnary ?_).trans
    (length_encList_sublist encRule (List.filter_sublist ..))
  intro r _
  simp only [encRule, length_encProd]
  omega

theorem eval_time :
    ComputableInPolyTime (fun p : Code × List Bool => eval p.1 p.2)
      (encProd encCode encBits) encBool := by
  have hc := ComputableInPolyTime.fst encCode encBits
  have hs := ComputableInPolyTime.foldlWith_of_bounded_growth (step := step)
    (ComputableInPolyTime.snd encCode encBits) hc
    (ComputableInPolyTime.const []) step_time hc.polyBounded_length (by
      intro p a L h
      exact (step_size _ _ _).trans ((SizedListEncoding.length_elem_le
        (encA := encLayer) (encL := encCode) p.1 L h).trans (Nat.le_add_left ..)))
  exact ComputableInPolyTime.anyWithInput (test := fun _ i => i == 0) hs (by fun_prop)

end MonotoneCircuit

open MonotoneCircuit

def IsMP (G : ∀ n : ℕ, Finset (Fin n) → Prop) : Prop :=
  ∃ gen : ℕ → Code, ComputableInPolyTime gen encUnary encCode ∧
    ∀ n A, eval (gen n) (coalitionBits A) = true ↔ G n A

namespace IsMP

variable {G : ∀ n : ℕ, Finset (Fin n) → Prop}

theorem monotone (h : IsMP G) (n : ℕ) : Monotone (G n) := by
  obtain ⟨gen,_,he⟩ := h
  intro A B hab ha
  exact (he _ _).mp (eval_mono _ hab ((he _ _).mpr ha))

theorem polyTime (h : IsMP G) :
    ∃ f : ℕ × List Bool → Bool, ComputableInPolyTime f (encProd encUnary encBits) encBool ∧
      ∀ n A, f (n, coalitionBits A) = true ↔ G n A := by
  obtain ⟨gen,hg,he⟩ := h
  exact ⟨_, eval_time.comp ((hg.comp (ComputableInPolyTime.fst encUnary encBits)).prod
    (ComputableInPolyTime.snd encUnary encBits)), he⟩

theorem polySize (h : IsMP G) :
    ∃ gen : ℕ → Code, ComputableInPolyTime gen encUnary encCode ∧
      Cslib.PolynomiallyBounded (fun n => gateCount (gen n)) ∧
      ∀ n A, eval (gen n) (coalitionBits A) = true ↔ G n A := by
  obtain ⟨gen,hg,he⟩ := h
  refine ⟨gen,hg,PolyBounded.polynomiallyBounded ?_,he⟩
  change PolyBounded (fun n : ℕ => n) _
  simpa only [encUnary_apply, List.length_replicate] using
    hg.polyBounded_length.mono (fun n => gateCount_le (gen n))

end IsMP
end SSOWF
