import SSOWF.Sampled
import SSOWF.OneWay

/-! Necessity uses the privacy game for just one efficiently sampled forbidden coalition. -/

namespace SSOWF
open Cslib.Crypto

variable {G : AccessFamily}

theorem Padded.oneWay (c : Padded G) (d : Dealer) (hc : d.Decodes G)
    (hp : ComputationallyIndistinguishable
      (d.ensemble c.sampler false) (d.ensemble c.sampler true)) : OWF :=
  (d.challenge c.sampler).oneWay (c.easy d hc) (d.hard _ hp)

theorem Padded.necessity (c : Padded G) (h : Sharing G) : OWF := by
  obtain ⟨d,hc,hp⟩ := h
  exact c.oneWay d (d.correct_decodes hc) (hp _ c.legal)

end SSOWF
