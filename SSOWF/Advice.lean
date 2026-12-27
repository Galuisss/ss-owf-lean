import SSOWF.Advice.Amplify
import SSOWF.Uniform

/-! Nonuniform privacy with a uniform dealer implies nonuniform hardness of
a uniform length-preserving function. -/

noncomputable section
namespace SSOWF
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

namespace Advice
open OneWayLengthPreserving

theorem preserve_length {f : Word → Word} (hf : NonuniformOneWay f) : AdviceOWF := by
  obtain ⟨g,L,hg,hlen,hL⟩ := hf.exists_fixedOutputLength
  have hm : ComputableInPolyTime (schedule L) encUnary encUnary := by
    realize_ppt [schedule]
  have hcore : ComputableInPolyTime (fun p : ℕ × Word => core g p.1 p.2)
      (encProd encUnary encBits) encBits := by
    have := hg.polyTime
    realize_ppt [core]
  have hr : NonuniformOneWay (OneWayReindex.reindex (schedule L) (core g)) := by
    refine reindex_strong (core g) hm (fun n => by unfold schedule; omega) hcore ?_
    intro I hI
    obtain ⟨a,P,ha,hp,hI⟩ := hI
    let Q := fun v : (ℕ × Word) × Word => List.take v.1.1 <$> P v
    have hQ : IsPPTOn encAdvisedInput encBits Q := by
      realize_ppt [Q, encAdvisedInput, encAdvisedInputWith]
    have e : (fun n y => List.take n <$> I n y) = fun n y => Q ((n,a n),y) := by
      funext n y
      rw [hI]
    unfold familySucc
    simp only [eval_familyInversionGame_core, e]
    exact hg.inversion_negligible Q hQ ha
  refine ⟨lengthPreserving g L, NonuniformOneWay.of_inversion_negligible ?_ ?_,
    length_lengthPreserving g L⟩
  · have := hr.polyTime
    realize_ppt [lengthPreserving, fit]
  · intro P hp a ha
    let Q := fun v : (ℕ × Word) × Word => P (v.1,fit v.1.1 v.2)
    have hQ : IsPPTOn encAdvisedInput encBits Q := by
      exact hp.preprocess (by realize_ppt [encAdvisedInput, encAdvisedInputWith, fit])
    apply negligible_of_eventually_le (hr.inversion_negligible Q hQ ha)
    filter_upwards [eventually_ge_atTop (schedule L 0)] with n hn
    exact inversion_le hlen (fun m y => P ((m,a m),y)) hn

end Advice

def Dealer.AdvicePrivate (d : Dealer) (G : AccessFamily) : Prop :=
  ∀ s : Sampler, s.Legal G →
    NonuniformlyIndistinguishable (d.ensemble s false) (d.ensemble s true)

def AdviceSharing (G : AccessFamily) : Prop :=
  ∃ d : Dealer, d.Correct G ∧ d.AdvicePrivate G

def AdviceCSS (C : AccessFamily → Prop) : Prop := ∀ G, C G → AdviceSharing G

theorem Padded.oneWay_advice {G : AccessFamily} (c : Padded G) (d : Dealer)
    (hc : d.Decodes G) (hp : NonuniformlyIndistinguishable
      (d.ensemble c.sampler false) (d.ensemble c.sampler true)) : AdviceOWF := by
  obtain ⟨f,q,hf,hq,hw⟩ := Advice.weak (d.challenge c.sampler) (c.easy d hc)
    (Advice.hard_of_private _ _ hp)
  obtain ⟨_,h⟩ := Advice.amplify hf (q := fun n => q.eval n) (by fun_prop) hq hw
  exact Advice.preserve_length h

theorem Padded.necessity_advice {G : AccessFamily} (c : Padded G) (h : AdviceSharing G) :
    AdviceOWF := by
  obtain ⟨d,hc,hp⟩ := h
  exact c.oneWay_advice d (d.correct_decodes hc) (hp _ c.legal)

theorem witness_advice_implies_owf : AdviceSharing witness → AdviceOWF :=
  signedWitness.necessity_advice

theorem advice_css_mP_implies_owf (h : AdviceCSS IsMP) : AdviceOWF :=
  witness_advice_implies_owf (h witness witness_isMP)

theorem advice_css_monotoneP_implies_owf (h : AdviceCSS IsMonotoneP) : AdviceOWF :=
  witness_advice_implies_owf (h witness (mp_sub_monoP witness_isMP))

end SSOWF
