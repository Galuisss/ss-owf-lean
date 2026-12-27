import SSOWF.Yao
import SSOWF.Fixed

/-! Fixed, possibly noncomputable sequences of forbidden coalitions. The reduction
carries the coalition together with the distinguisher's advice. The sampler state
is empty and its framing is removed before running the distinguisher. -/

noncomputable section
namespace SSOWF.Yao.Network
open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM Filter

variable {G : AccessFamily} (W : Network G)

def constSampler (B : Word) : Sampler where
  size _ := 0
  run _ _ := B
  size_time := .const 0
  run_time := .const B

theorem constSampler_view (d : Dealer) {n : ℕ} (A : Finset (Fin n)) (b : Bool) :
    (d.ensemble (constSampler (coalitionBits A)) b n).map dropDelimited = d.fixedView A b := by
  simp only [Dealer.ensemble,constSampler,uniformList_zero,PMF.pure_bind,PMF.map_comp,
    Function.comp_def,packBits,encProd_apply,encBits_apply,dropDelimited_delimit_append,Dealer.fixedView]

private theorem drop_state (X : PMF Word) (D : Word → ProbComp Bool) :
    distinguishingGame X (fun y => D (dropDelimited y)) =
      distinguishingGame (X.map dropDelimited) D := by
  simp only [distinguishingGame_eq_bind,PMF.monad_bind_eq_bind,PMF.bind_map,Function.comp_def]

theorem simulate_fixed_time (gen : Word → Word) (b : Bool)
    (hg : ComputableInPolyTime gen encBits encBits) :
    IsPPTOn (encProd encUnary (encProd encBits (encProd encUnary encBits))) encBits
      (fun p => W.simulate gen (constSampler p.2.1) p.1 b p.2.2.1 p.2.2.2) := by
  have := W.trial_time gen b hg
  have := W.nodes_time
  have := W.count_time
  realize_ppt [simulate,constSampler,packBits]

abbrev FixedInput := (ℕ × (Word × Word)) × Word

def fixedTest (gen : Word → Word) (b : Bool) (D : DInput → ProbComp Bool) (p : FixedInput) :=
  W.reduce gen (constSampler p.1.2.2) b p.1.1
    (fun y => D ((p.1.1,p.1.2.1),dropDelimited y)) p.2

theorem fixedTest_time (gen : Word → Word) (b : Bool)
    (hg : ComputableInPolyTime gen encBits encBits)
    {D : DInput → ProbComp Bool} (hD : IsPPTOn encAdvisedInput encBool D) :
    IsPPTOn (encAdvisedInputWith (encProd encBits encBits)) encBool (W.fixedTest gen b D) := by
  have := W.nodes_time
  have := W.simulate_fixed_time gen b hg
  have := ComputableInPolyTime.dropDelimited
  unfold encAdvisedInput encAdvisedInputWith at *
  realize_ppt [fixedTest,reduce]

theorem fixed_to_ideal {g : Word → Word} (hg : NonuniformPRG g W.stretch)
    (A : ∀ n, Finset (Fin n)) (hA : ∀ᶠ n in atTop, ¬ G n (A n)) (b : Bool) :
    NonuniformlyIndistinguishable
      (fun n => (W.dealer (W.shorten g) (W.shorten_time hg.polyTime)).fixedView (A n) b)
      (fun n => (W.experiment (W.shorten g) (constSampler (coalitionBits (A n))) n false
        (W.nodes n)).map dropDelimited) := by
  intro a ha D hD
  let adv := fun n => (a n, coalitionBits (A n))
  have hadv : PolynomiallyBounded (fun n => (encProd encBits encBits (adv n)).length) := by
    simp only [adv,length_encProd,encBits_apply,coalitionBits,List.length_ofFn]
    exact (((PolynomiallyBounded.const 2).mul ha).add (.const 1)).add PolynomiallyBounded.id
  have hs := W.shorten_secure (hg.secure _ hadv)
  have htest := hs.negligible_encoded (encAdvice := encProd encBits encBits) (advice := adv)
    (W.fixedTest_time (W.shorten g) b (W.shorten_time hg.polyTime) hD)
  apply negligible_of_eventually_le (htest.polynomiallyBounded_mul W.loss_poly)
  filter_upwards [hA] with n hn
  let s := constSampler (coalitionBits (A n))
  have hlegal : LegalAt s G n := fun _ _ => ⟨A n,rfl,hn⟩
  have h := W.reduction (W.shorten g) s b n hlegal (fun y => D ((n,a n),dropDelimited y))
  rw [W.start _ b s (W.shorten_time hg.polyTime),W.finish _ b s hlegal,
    drop_state _ (fun y => D ((n,a n),y)),drop_state _ (fun y => D ((n,a n),y)),
    constSampler_view] at h
  exact h.le

theorem fixed_privacy {g : Word → Word} (hg : NonuniformPRG g W.stretch) :
    (W.dealer (W.shorten g) (W.shorten_time hg.polyTime)).FixedPrivate G := by
  intro A hA a ha
  exact Game.Indistinguishable.trans (W.fixed_to_ideal hg A hA false a ha)
    (Game.Indistinguishable.symm (W.fixed_to_ideal hg A hA true a ha))

end SSOWF.Yao.Network
