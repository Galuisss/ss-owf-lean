import SSOWF.Advice

/-! For polynomial advice, even arbitrary fixed sequences of forbidden sets suffice.
The maximizing tape is part of the distinguisher's advice, never the dealer's. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal Classical

namespace Dealer

def fixedView (d : Dealer) {n : ℕ} (A : Finset (Fin n)) (b : Bool) : PMF Word :=
  (BitString.uniformList (d.coins n)).map fun r =>
    showTo n (coalitionBits A) (d.share n b r)

def FixedPrivate (d : Dealer) (G : AccessFamily) : Prop :=
  ∀ A : ∀ n, Finset (Fin n), (∀ᶠ n in atTop, ¬ G n (A n)) →
    NonuniformlyIndistinguishable (fun n => d.fixedView (A n) false)
      (fun n => d.fixedView (A n) true)

end Dealer

lemma mixture {T : Type} [Fintype T] [Nonempty T] (g : Bool → T → Game) (s : T)
    (h : ∀ t, Game.advantage (g false t) (g true t) ≤ Game.advantage (g false s) (g true s)) :
    Game.advantage ((PMF.uniformOfFintype T).bind (g false))
      ((PMF.uniformOfFintype T).bind (g true)) ≤ Game.advantage (g false s) (g true s) := by
  let Δ t := (g false t true).toReal - (g true t true).toReal
  let B : ℝ := Game.advantage (g false s) (g true s)
  have he (t : T) : -B ≤ Δ t ∧ Δ t ≤ B := by
    have ha := NNReal.coe_le_coe.mpr (h t)
    rw [Game.coe_advantage] at ha
    exact abs_le.mp ha
  apply NNReal.coe_le_coe.mp
  rw [Game.coe_advantage, Game.coe_succProbability, Game.coe_succProbability,
    uniform_bind_avg, uniform_bind_avg, ← avg_sub]
  change |avg Δ| ≤ B
  exact abs_le.mpr ⟨(avg_const (ι := T) (-B)).symm.le.trans
    (avg_mono fun t => (he t).1), avg_le fun t => (he t).2⟩

namespace Padded
variable {G : AccessFamily} (c : Padded G) (d : Dealer)

def conditionalGame (D : Distinguisher) (n : ℕ) (b : Bool) (t : Bits (c.sampler.size n)) : Game :=
  distinguishingGame (d.fixedView (c.neg n t ∪ c.common n) b)
    (fun y => D n (packBits (List.ofFn t) y))

lemma sampled_eq (D : Distinguisher) {n : ℕ} (h : ∀ t,
    c.sampler.run n (List.ofFn t) = coalitionBits (c.neg n t ∪ c.common n)) (b : Bool) :
    distinguishingGame (d.ensemble c.sampler b n) (D n) =
      (PMF.uniformOfFintype _).bind (c.conditionalGame d D n b) := by
  unfold conditionalGame
  simp only [Dealer.fixedView, distinguishingGame_eq_bind, Dealer.ensemble,
    BitString.uniformList, PMF.monad_bind_eq_bind, PMF.bind_map, PMF.bind_bind,
    Function.comp_def, h]

lemma fixed_to_sampled (hp : d.FixedPrivate G) :
    NonuniformlyIndistinguishable (d.ensemble c.sampler false) (d.ensemble c.sampler true) := by
  intro a ha P hP
  let D : Distinguisher := fun n y => P ((n,a n),y)
  let game := c.conditionalGame d D
  have best (n : ℕ) := Finset.exists_max_image Finset.univ
    (fun t => Game.advantage (game n false t) (game n true t)) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_true_left] at best
  choose s hs using best
  let A := fun n => c.neg n (s n) ∪ c.common n
  let adv := fun n => (a n, List.ofFn (s n))
  let Q := fun v : (ℕ × (Word × Word)) × Word =>
    P ((v.1.1,v.1.2.1),packBits v.1.2.2 v.2)
  have hadv : PolynomiallyBounded (fun n =>
      (encProd encBits encBits (adv n)).length) := by
    simp only [adv, length_encProd, encBits_apply, List.length_ofFn]
    exact (((PolynomiallyBounded.const 2).mul ha).add (.const 1)).add
      (unary_bound c.sampler.size_time)
  have hQ : IsPPTOn (encAdvisedInputWith (encProd encBits encBits)) encBool Q :=
    hP.preprocess (by realize_ppt [encAdvisedInput, encAdvisedInputWith, packBits])
  have hf := (hp A (c.rejects.mono fun n hn => hn (s n)) _ hadv).negligible_encoded
    (advice := adv) (encAdvice := encProd encBits encBits) hQ
  apply negligible_of_eventually_le hf
  filter_upwards [c.run] with n hn
  change Game.advantage (distinguishingGame (d.ensemble c.sampler false n) (D n))
      (distinguishingGame (d.ensemble c.sampler true n) (D n)) ≤ _
  rw [c.sampled_eq d D hn, c.sampled_eq d D hn]
  exact mixture (game n) (s n) (hs n)

include c in
theorem fixed_necessity (hc : d.Decodes G) (hp : d.FixedPrivate G) : AdviceOWF :=
  c.oneWay_advice d hc (c.fixed_to_sampled d hp)

end Padded
end SSOWF
