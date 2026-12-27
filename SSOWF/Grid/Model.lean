import SSOWF.Grid.Index
import SSOWF.Advice

/-! Two-parameter definition. Both unary lengths are inputs to every machine.
For every polynomially bounded choice N of party counts, even a noncomputable one,
correctness and privacy are asymptotic in the security parameter alone. -/

noncomputable section
namespace SSOWF.Grid
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal

structure Dealer where
  coins : Param → ℕ
  share : Param → Bool → Word → Transcript
  coins_time : ComputableInPolyTime coins encParam encUnary
  share_time : ComputableInPolyTime (fun q : Param × Bool × Word => share q.1 q.2.1 q.2.2)
    (encProd encParam (encProd encBool encBits)) encTranscript
  length : ∀ p b r, r.length = coins p → (share p b r).2.length = p.2

structure Sampler where
  size : Param → ℕ
  run : Param → Word → Word
  size_time : ComputableInPolyTime size encParam encUnary
  run_time : ComputableInPolyTime (fun q : Param × Word => run q.1 q.2)
    (encProd encParam encBits) encBits

def Sampler.Legal (s : Sampler) (G : AccessFamily) (N : ℕ → ℕ) : Prop :=
  ∀ᶠ k in atTop, ∀ t : Bits (s.size (k,N k)), ∃ A : Finset (Fin (N k)),
    s.run (k,N k) (List.ofFn t) = coalitionBits A ∧ ¬G (N k) A

abbrev Test := (Param × Word) × Word → ProbComp Bool
abbrev encTest := encProd (encProd encParam encBits) encBits

namespace Dealer
variable (d : Dealer)

def ensemble (s : Sampler) (b : Bool) (p : Param) : PMF Word :=
  (BitString.uniformList (s.size p)).bind fun t =>
    (BitString.uniformList (d.coins p)).map fun r =>
      packBits t (showTo p.2 (s.run p t) (d.share p b r))

def Correct (G : AccessFamily) : Prop :=
  ∃ R : Param × Word → ProbComp Bool, IsPPTOn (encProd encParam encBits) encBool R ∧
  ∀ N : ℕ → ℕ, PolynomiallyBounded N →
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ᶠ k in atTop, ∀ A, G (N k) A → ∀ b : Bool,
        avg (fun r : Bits (d.coins (k,N k)) =>
          let v := showTo (N k) (coalitionBits A) (d.share (k,N k) b (List.ofFn r))
          (ProbComp.eval (R ((k,N k),packBits (coalitionBits A) v)) (!b)).toReal) ≤ ε k

def PrivateWith (G : AccessFamily) (advice : ℕ → Word) : Prop :=
  ∀ N : ℕ → ℕ, PolynomiallyBounded N →
    ∀ s : Sampler, s.Legal G N → ∀ D : Test, IsPPTOn encTest encBool D →
      Negligible (fun k =>
        let p := (k,N k)
        let game := fun b => distinguishingGame (d.ensemble s b p)
          (fun y => D ((p,advice k),y))
        Game.advantage (game false) (game true))

/-- The empty advice word gives the ordinary uniform test. -/
def Private (G : AccessFamily) : Prop := d.PrivateWith G (fun _ => [])

def AdvicePrivate (G : AccessFamily) : Prop :=
  ∀ a : ℕ → Word, PolynomiallyBounded (fun k => (a k).length) → d.PrivateWith G a

def diagonal : SSOWF.Dealer where
  coins n := d.coins (n,n)
  share n := d.share (n,n)
  coins_time := d.coins_time.comp' (g := fun n => (n,n)) (by polytime [encParam])
  share_time := d.share_time.comp' (g := fun q : ℕ × Bool × Word => ((q.1,q.1),q.2))
    (by polytime [encParam])
  length n := d.length (n,n)

lemma correct_diagonal {G : AccessFamily} (h : d.Correct G) : d.diagonal.Correct G := by
  obtain ⟨R,hR,hrec⟩ := h
  obtain ⟨ε,he,hr⟩ := hrec id PolynomiallyBounded.id
  exact ⟨fun n y => R ((n,n),y),hR.preprocess (prepare := fun p : ℕ × Word => ((p.1,p.1),p.2)) (by polytime [encParam]), ε,he,hr⟩

def promote (s : SSOWF.Sampler) : Sampler where
  size p := s.size p.2
  run p := s.run p.2
  size_time := s.size_time.comp' (g := Prod.snd) (by polytime [encParam])
  run_time := s.run_time.comp' (g := fun p : Param × Word => (p.1.2,p.2))
    (by polytime [encParam])

lemma private_diagonal {G : AccessFamily} {a : ℕ → Word} (h : d.PrivateWith G a)
    {s : SSOWF.Sampler} (hs : s.Legal G) :
    IndistinguishableWithAdvice a (d.diagonal.ensemble s false) (d.diagonal.ensemble s true) := by
  intro P hP
  let D := fun q : (Param × Word) × Word => P ((q.1.1.1,q.1.2),q.2)
  have hD : IsPPTOn encTest encBool D :=
    hP.preprocess (by polytime [encAdvisedInput, encAdvisedInputWith, encTest, encParam])
  exact h id PolynomiallyBounded.id (promote s) hs D hD

end Dealer

def Sharing (G : AccessFamily) : Prop := ∃ d : Dealer, d.Correct G ∧ d.Private G
def AdviceSharing (G : AccessFamily) : Prop := ∃ d : Dealer, d.Correct G ∧ d.AdvicePrivate G
def CSS (C : AccessFamily → Prop) : Prop := ∀ G, C G → Sharing G
def AdviceCSS (C : AccessFamily → Prop) : Prop := ∀ G, C G → AdviceSharing G

theorem diagonal {G : AccessFamily} (h : Sharing G) : SSOWF.Sharing G := by
  obtain ⟨d,hc,hp⟩ := h
  exact ⟨d.diagonal, d.correct_diagonal hc, fun _ hs =>
    computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mpr
      (d.private_diagonal hp hs)⟩

theorem diagonal_advice {G : AccessFamily} (h : AdviceSharing G) : SSOWF.AdviceSharing G := by
  obtain ⟨d,hc,hp⟩ := h
  exact ⟨d.diagonal, d.correct_diagonal hc, fun _ hs a ha =>
    d.private_diagonal (hp a ha) hs⟩

end SSOWF.Grid
