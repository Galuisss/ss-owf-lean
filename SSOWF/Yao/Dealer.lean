import SSOWF.Yao.Network
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Probability.BitString.List

/-! For each numbered rule, encrypt its target with one distinct block from each
premise's generator output. Only the input keys are shared privately. -/

namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Turing.MultiTapeTM

variable {G : AccessFamily} (W : Network G)

def key (n : ℕ) (tape : Word) (i : ℕ) : Word := listRow n i tape

def payload (n : ℕ) (b : Bool) (tape : Word) (i : ℕ) : Word :=
  if i = W.nodes n then List.replicate n b else key n tape i

def maskRow (n r : ℕ) (pads : ℕ → Word) : Word :=
  listXor n ((List.range (W.nodes n)).map fun i =>
    if W.uses n r i then listRow n r (pads i) else [])

def cipher (gen : Word → Word) (n : ℕ) (b : Bool) (tape : Word) (r : ℕ) : Word :=
  listXor n [W.maskRow n r (fun i => gen (key n tape i)), W.payload n b tape (W.target n r)]

def share (gen : Word → Word) (n : ℕ) (b : Bool) (tape : Word) : Transcript :=
  (encList encBits ((List.range (W.count n)).map (W.cipher gen n b tape)),
    (List.range n).map (key n tape))

@[fun_prop] lemma repeat_time {α : Type} {enc : α ↪ Word} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hb : ComputableInPolyTime b enc encBool) :
    ComputableInPolyTime (fun x => List.replicate (n x) (b x)) enc encBits := by
  have hh := ComputableInPolyTime.ite' hb
    ((ComputableInPolyTime.bitsReplicate true).comp hn)
    ((ComputableInPolyTime.bitsReplicate false).comp hn)
  apply ComputableInPolyTime.of_enc_eq hh
  intro x
  cases b x <;> rfl

lemma share_time (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (fun p : ℕ × Bool × Word => W.share gen p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBool encBits)) encTranscript := by
  have := W.nodes_time
  have := W.count_time
  have := W.target_time
  have := W.uses_time
  realize_ppt [share, cipher, maskRow, payload, key, encTranscript]

def dealer (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits) : Dealer where
  coins n := W.nodes n * n
  share := W.share gen
  coins_time := by have := W.nodes_time; polytime
  share_time := W.share_time gen hg
  length _ _ _ _ := by simp [share]

def stretch (n : ℕ) := W.count n * n + (n + 1)

theorem stretch_time : ComputableInPolyTime W.stretch encUnary encUnary := by
  have := W.count_time
  polytime [stretch]

theorem expands (n : ℕ) : n < W.stretch n := by unfold stretch; omega

end SSOWF.Yao.Network
