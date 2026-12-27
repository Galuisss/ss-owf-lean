import SSOWF.Yao.Uniform
import SSOWF.Yao.Correct
import SSOWF.Yao.Privacy
import CslibFrontier.Crypto.Computational.OneWayToPRG

/-! Sufficiency for monotone circuits. The dealer and the reconstructor are uniform
in both versions. The construction uses exactly n bits per private share. -/

namespace SSOWF
open Cslib Cslib.Crypto Turing.MultiTapeTM

theorem owf_implies_css_mP (h : OWF) : CSS IsMP := by
  intro G hG
  obtain ⟨W⟩ := Yao.ofMP hG
  obtain ⟨_,hf,_⟩ := h
  obtain ⟨_,hp⟩ := hf.exists_pseudorandomGenerator
  have hg := hp.amplify W.stretch W.stretch_time W.expands
  exact ⟨_, W.correct _ (W.shorten_time hg.polyTime), W.privacy hg⟩

theorem advice_owf_implies_css_mP (h : AdviceOWF) : AdviceCSS IsMP := by
  intro G hG
  obtain ⟨W⟩ := Yao.ofMP hG
  obtain ⟨_,hf,_⟩ := h
  obtain ⟨_,hp⟩ := hf.exists_nonuniformPRG
  have hg := hp.amplify W.stretch W.stretch_time W.expands
  exact ⟨_, W.correct _ (W.shorten_time hg.polyTime), W.advice_privacy hg⟩

theorem css_mP_iff_owf : CSS IsMP ↔ OWF :=
  ⟨css_mP_implies_owf,owf_implies_css_mP⟩

theorem advice_css_mP_iff_owf : AdviceCSS IsMP ↔ AdviceOWF :=
  ⟨advice_css_mP_implies_owf,advice_owf_implies_css_mP⟩

end SSOWF
