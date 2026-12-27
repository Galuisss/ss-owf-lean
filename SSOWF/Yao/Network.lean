import SSOWF.Sharing

/-! A numbered monotone rule system. Vertices below n are the parties, vertices from n
to nodes n - 1 are intermediate wires, and vertex nodes n carries the secret. -/

namespace SSOWF.Yao
open Turing.MultiTapeTM

structure Network (G : AccessFamily) where
  nodes : ℕ → ℕ
  count : ℕ → ℕ
  target : ℕ → ℕ → ℕ
  uses : ℕ → ℕ → ℕ → Bool
  live : ℕ → Word → ℕ → Bool
  nodes_time : ComputableInPolyTime nodes encUnary encUnary
  count_time : ComputableInPolyTime count encUnary encUnary
  target_time : ComputableInPolyTime (fun p : ℕ × ℕ => target p.1 p.2)
    (encProd encUnary encUnary) encUnary
  uses_time : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => uses p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encUnary encUnary)) encBool
  live_time : ComputableInPolyTime (fun p : ℕ × Word × ℕ => live p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encUnary)) encBool
  nodes_ge : ∀ n, n ≤ nodes n
  target_bounds : ∀ n r, r < count n → n ≤ target n r ∧ target n r ≤ nodes n
  uses_lt : ∀ n r i, r < count n → i < nodes n → uses n r i = true → i < target n r
  live_input : ∀ n (A : Finset (Fin n)) (i : Fin n),
    live n (coalitionBits A) i.val = true ↔ i ∈ A
  live_aux : ∀ n (A : Finset (Fin n)) i, n ≤ i → i ≤ nodes n →
    (live n (coalitionBits A) i = true ↔ ∃ r < count n, target n r = i ∧
      ∀ j < nodes n, uses n r j = true → live n (coalitionBits A) j = true)
  live_output : ∀ n (A : Finset (Fin n)), live n (coalitionBits A) (nodes n) = true ↔ G n A

end SSOWF.Yao
