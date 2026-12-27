import SSOWF.Yao.Reduction
import SSOWF.Advice

/-! The simulated last view depends only on the chosen forbidden coalition and public
randomness. The same argument works for every fixed advice family. -/

noncomputable section
namespace SSOWF.Yao.Network
open Cslib Cslib.Crypto Cslib.Probability Cslib.BitString Turing.MultiTapeTM Filter

variable {G : AccessFamily} (W : Network G)

lemma sampler_legal {s : Sampler} (hs : s.Legal G) : ∀ᶠ n in atTop, LegalAt s G n := by
  filter_upwards [hs] with n hn
  intro state hstate
  simpa only [ofFn_ofList (length_of_mem_support_uniformList hstate)] using
    hn (ofList _ state)

lemma loss_poly : PolynomiallyBounded (fun n => dyadicSize (W.nodes n)) :=
  ((PolynomiallyBounded.const 2).mul ((unary_bound W.nodes_time).add (.const 1))).mono_of_le
    (fun _ => dyadicSize_le _)

theorem to_ideal (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits)
    {a : ℕ → Word} (h : IndistinguishableWithAdvice a (generatorEnsemble gen)
      (fun n => uniformList (W.count n * n))) {s : Sampler} (hs : s.Legal G) (b : Bool) :
    IndistinguishableWithAdvice a ((W.dealer gen hg).ensemble s b)
      (fun n => W.experiment gen s n false (W.nodes n)) := by
  intro D hD
  have hd := h (W.transform gen s b D) (W.transform_time gen s b hg hD)
  apply negligible_of_eventually_le (hd.polynomiallyBounded_mul W.loss_poly)
  filter_upwards [sampler_legal hs] with n hn
  have hh := W.reduction gen s b n hn (fun y => D ((n,a n),y))
  rw [W.start gen b s hg, W.finish gen b s hn] at hh
  exact hh.le

theorem privacy_advice (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits)
    {a : ℕ → Word} (h : IndistinguishableWithAdvice a (generatorEnsemble gen)
      (fun n => uniformList (W.count n * n))) {s : Sampler} (hs : s.Legal G) :
    IndistinguishableWithAdvice a
      ((W.dealer gen hg).ensemble s false) ((W.dealer gen hg).ensemble s true) :=
  Game.Indistinguishable.trans (W.to_ideal gen hg h hs false)
    (Game.Indistinguishable.symm (W.to_ideal gen hg h hs true))

def shorten (g : Word → Word) (x : Word) := (g x).take (W.count x.length * x.length)

lemma shorten_time {g : Word → Word} (hg : ComputableInPolyTime g encBits encBits) :
    ComputableInPolyTime (W.shorten g) encBits encBits := by
  have := W.count_time
  realize_ppt [shorten]

lemma shorten_secure {g : Word → Word} {a : ℕ → Word}
    (h : IndistinguishableWithAdvice a (generatorEnsemble g)
      (fun n => uniformList (W.stretch n))) :
    IndistinguishableWithAdvice a (generatorEnsemble (W.shorten g))
      (fun n => uniformList (W.count n * n)) := by
  have := W.count_time
  have ht := h.map (f := fun n w => w.take (W.count n*n)) (by realize_ppt)
  have hr (n : ℕ) : (generatorEnsemble g n).map (List.take (W.count n*n)) =
      generatorEnsemble (W.shorten g) n := by
    rw [generatorEnsemble, PMF.map_comp, generatorEnsemble]
    apply PMF.map_congr_on_support
    intro x hx
    simp only [shorten, Function.comp_apply, length_of_mem_support_uniformList hx]
  have hu (n : ℕ) : (uniformList (W.stretch n)).map (List.take (W.count n*n)) =
      uniformList (W.count n*n) := uniformList_take (Nat.le_add_right ..)
  simp only [hr,hu] at ht
  exact ht

theorem privacy {g : Word → Word} (hg : PseudorandomGenerator g W.stretch) :
    (W.dealer (W.shorten g) (W.shorten_time hg.polyTime)).Private G := by
  intro s hs
  apply computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mpr
  exact W.privacy_advice _ _ (W.shorten_secure
    (computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mp
      hg.indistinguishable)) hs

theorem advice_privacy {g : Word → Word} (hg : NonuniformPRG g W.stretch) :
    (W.dealer (W.shorten g) (W.shorten_time hg.polyTime)).AdvicePrivate G :=
  fun _ hs a ha => W.privacy_advice _ _ (W.shorten_secure (hg.secure a ha)) hs

end SSOWF.Yao.Network
