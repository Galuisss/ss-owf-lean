import SSOWF.Circuit.Model
import SSOWF.Tapes
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Tactic.RealizePPT

/-! Explicit binary AND/OR circuits. A layer is a list of ordinary binary trees.
A source reads the original input or a preceding-layer output. Reuse across trees
is by numbered wire, so each AND/OR constructor is charged exactly once. -/

namespace SSOWF.Binary
open Turing.MultiTapeTM

inductive Tree where
  | lit (value : Bool)
  | src (previous : Bool) (i : ℕ)
  | gate (conj : Bool) (left right : Tree)

namespace Tree

def eval (input prev : Word) : Tree → Bool
  | .lit b => b
  | .src p i => (if p then prev else input).getD i false
  | .gate c x y =>
    if c then eval input prev x && eval input prev y else eval input prev x || eval input prev y

def count : Tree → ℕ
  | .gate _ x y => count x + count y + 1
  | _ => 0

def height : Tree → ℕ
  | .gate _ x y => max (height x) (height y) + 1
  | _ => 0

abbrev Token := ℕ × Bool × ℕ
abbrev encToken := encProd encUnary (encProd encBool encUnary)

/-- Prefix encoding. The symbol specifies the number of subtrees. -/
def code : Tree → List Token
  | .lit b => [(0,b,0)]
  | .src p i => [(1,p,i)]
  | .gate c x y => (2,c,0) :: (code x ++ code y)

theorem parse (x y : Tree) (s t : List Token)
    (h : code x ++ s = code y ++ t) : x = y ∧ s = t := by
  induction x generalizing y s t with
  | lit b => cases y <;> simp [code] at h ⊢; exact h
  | src p i => cases y <;> simp [code] at h ⊢; tauto
  | gate c x₁ x₂ h₁ h₂ =>
    cases y with
    | lit | src => simp [code] at h
    | gate c' y₁ y₂ =>
      simp [code, List.append_assoc] at h
      obtain ⟨rfl,he⟩ := h₁ y₁ _ _ h.2
      obtain ⟨rfl,rfl⟩ := h₂ y₂ _ _ he
      simp [h.1]

def enc : Tree ↪ Word where
  toFun t := encList encToken (code t)
  inj' := fun x y h => (parse x y [] [] (by
    simp only [List.append_nil]; exact (encList encToken).injective h)).1

lemma code_gate (c : Bool) (x y : Tree) :
    enc (.gate c x y) = delimit (encToken (2,c,0)) ++ (enc x ++ enc y) := by
  change encList encToken (code _) = _
  rw [code, encList_cons, encList_append]
  rfl

@[fun_prop] lemma src_time {α : Type} {e : α ↪ Word} (p : Bool) {i : α → ℕ}
    (h : ComputableInPolyTime i e encUnary) :
    ComputableInPolyTime (fun a => src p (i a)) e enc := by
  have ht : ComputableInPolyTime (fun a => [(1,p,i a)]) e (encList encToken) := by
    polytime [encToken]
  exact ht.of_enc_eq (fun a => rfl)

@[fun_prop] lemma gate_time {α : Type} {e : α ↪ Word} (c : Bool) {x y : α → Tree}
    (hx : ComputableInPolyTime x e enc) (hy : ComputableInPolyTime y e enc) :
    ComputableInPolyTime (fun a => gate c (x a) (y a)) e enc := by
  have h₁ := hx.encoding_comp
  have h₂ := hy.encoding_comp
  have ht : ComputableInPolyTime
      (fun a => delimit (encToken (2,c,0)) ++ (enc (x a) ++ enc (y a))) e encBits := by
    polytime
  exact ht.of_enc_eq fun _ => code_gate _ _ _

end Tree
abbrev Layer := List Tree
abbrev Code := List Layer
abbrev encLayer := encList Tree.enc
abbrev encCode := encList encLayer

def step (input prev : Word) (l : Layer) := l.map (Tree.eval input prev)
def eval (C : Code) (x : Word) := (C.foldl (step x) []).getD 0 false
def gates (C : Code) := (C.map fun L => (L.map Tree.count).sum).sum

def layerDepth (l : Layer) := (l.map Tree.height).foldr max 0
def depth (C : Code) := (C.map layerDepth).sum

end SSOWF.Binary
