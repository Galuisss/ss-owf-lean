import SSOWF.Fiber
import CslibFrontier.Crypto.Computational.OneWay.Amplification
import CslibFrontier.Crypto.Computational.OneWay.LengthPreserving
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Tactic.RealizePPT

/-! A polynomial-time bit-string implementation of the prefix hashing reduction.
Lengths use the CSLib unary encoding, and all fields are independently framed. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM PrefixHash

namespace Prediction

variable (F : Prediction)

/-- The ignored n-bit prefix supplies the lower bound required for schedule reindexing. -/
def schedule (n : ℕ) : ℕ :=
  let m := F.width n
  n + (m + (m*m + indexWidth m))

theorem schedule_lb (n : ℕ) : n + 1 ≤ F.schedule n := by
  dsimp only [schedule, indexWidth]
  omega

theorem schedule_time : ComputableInPolyTime F.schedule encUnary encUnary := by
  have := F.width_time
  realize_ppt [schedule, indexWidth]

def packet (m j : ℕ) (a z y : Word) : Word :=
  encProd encUnary (encProd encUnary (encProd encBits (encProd encBits encBits)))
    (m,j,a,z,y)

lemma packet_eq {m j m' j' : ℕ} {a z y a' z' y' : Word} :
    packet m j a z y = packet m' j' a' z' y' ↔
    m = m' ∧ j = j' ∧ a = a' ∧ z = z' ∧ y = y' := by
  simp only [packet, Function.Embedding.apply_eq_iff_eq, Prod.mk.injEq]

def slice (n : ℕ) (raw : Word) := (raw.drop n).take (F.width n)

def core (n : ℕ) (raw : Word) : Word :=
  let m := F.width n
  let x := F.slice n raw
  let rest := (raw.drop n).drop m
  let a := rest.take (m*m)
  let j := index m (rest.drop (m*m))
  packet x.length j a (digest m j a x) (F.image n x)

theorem core_time : ComputableInPolyTime (fun q : ℕ × Word => F.core q.1 q.2)
    (encProd encUnary encBits) encBits := by
  have := F.width_time
  have := F.image_time
  realize_ppt [core, slice, packet, digest, index]

theorem core_good (n : ℕ) (r : Bits n) (x : Bits (F.width n))
    (a : Bits (F.width n * F.width n)) (u : Bits (indexWidth (F.width n))) :
    F.core n (List.ofFn r ++ (List.ofFn x ++ (List.ofFn a ++ List.ofFn u))) =
      packet (F.width n) (index (F.width n) (List.ofFn u)) (List.ofFn a)
        (digest (F.width n) (index (F.width n) (List.ofFn u)) (List.ofFn a) (List.ofFn x))
        (F.image n (List.ofFn x)) := by
  simp only [core, slice, List.drop_left' (List.length_ofFn (f := r)),
    List.drop_left' (List.length_ofFn (f := x)), List.drop_left' (List.length_ofFn (f := a)),
    List.take_left' (List.length_ofFn (f := x)), List.take_left' (List.length_ofFn (f := a)),
    List.length_ofFn]

/-- Preimages are checked for the original input length as well as the two images.
This allows the preimage returned by the outer inversion game to be arbitrarily short. -/
theorem core_sound (n : ℕ) (raw y a z : Word) (j : ℕ)
    (h : F.core n raw = packet (F.width n) j a z y) :
    valid (F.width n) (F.image n) y a j z (F.slice n raw) = true := by
  simp only [core, packet_eq] at h
  obtain ⟨hl,hj,ha,hz,hy⟩ := h
  exact valid_iff.mpr ⟨hl,hy,by rw [← hj,← ha]; exact hz⟩

abbrev Evaluator := (ℕ × Word) → Word → Word

/-- Enough coins to simulate the same inverter on every digest length for this image. -/
def budget (c d n : ℕ) (y : Word) : ℕ :=
  let m := F.width n
  c * (2*n + 2*(m*m) + 6*m + 6 + y.length)^d

theorem budget_ok (c d n : ℕ) (y a : Word) (j : ℕ)
    (ha : a.length = F.width n * F.width n) (hj : j ≤ F.width n) (z : Word)
    (hz : z.length ≤ j) :
    c * ((encProd encUnary encBits (n, packet (F.width n) j a z y)).length + 1)^d ≤
      F.budget c d n y := by
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp only [packet, length_encProd, encBits_apply, encUnary_apply, List.length_replicate]
  omega

def extract (E : Evaluator) (n : ℕ) : Pick :=
  fun y a j z coins =>
    F.slice n ((E (n, packet (F.width n) j a z y) coins).take (F.schedule n))

end Prediction
end SSOWF
