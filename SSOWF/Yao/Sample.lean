import SSOWF.Yao.Hybrid
import CslibFrontier.Crypto.Computational.Hybrid.Sequence

/-! Exact laws of the two simulations of an adjacent hybrid. -/

noncomputable section
namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability

variable {G : AccessFamily} (W : Network G)

def law (gen : Word → Word) (n : ℕ) (b : Bool) (a : Word) (j : ℕ) : PMF Word :=
  (uniformList (W.nodes n * n)).bind fun t =>
    (uniformList (W.count n * n)).map (W.hybrid gen n b a j t)

def hop (gen : Word → Word) (n : ℕ) (b : Bool) (a : Word) (j : ℕ) (z : Word) : PMF Word :=
  (uniformList (W.nodes n * n)).bind fun t =>
    (uniformList (W.count n * n)).map (W.trial gen n b a j z t)

variable (gen : Word → Word) {n : ℕ} (b : Bool) (A : Finset (Fin n))

theorem real_law {j : ℕ} (hj : j < W.nodes n) :
    ((uniformList n).map gen).bind (W.hop gen n b (coalitionBits A) j) =
      W.law gen n b (coalitionBits A) j := by
  rw [PMF.bind_map]
  cases h : W.live n (coalitionBits A) j
  · let T := uniformList (W.nodes n * n)
    let R := uniformList (W.count n * n)
    let f := fun t => R.map (W.hybrid gen n b (coalitionBits A) j t)
    refine Eq.trans (b := ((uniformList n).bind (fun x =>
      T.map (replaceRow n (W.nodes n) j x))).bind f) ?_ ?_
    · rw [PMF.bind_bind]
      apply PMF.bind_congr_on_support
      intro x hx
      rw [PMF.bind_map]
      apply PMF.bind_congr_on_support
      intro t _
      apply PMF.map_congr_on_support
      intro r _
      exact W.real_branch gen b A hj h (length_of_mem_support_uniformList hx) t r
    · rw [uniformList_replaceRow n _ ⟨j,hj⟩]
      rfl
  · unfold hop trial
    simp only [Function.comp_def, h, ite_true, PMF.bind_const, law]

theorem ideal_law {j : ℕ} (hj : j < W.nodes n) :
    (uniformList (W.count n * n)).bind (W.hop gen n b (coalitionBits A) j) =
      W.law gen n b (coalitionBits A) (j+1) := by
  cases h : W.live n (coalitionBits A) j
  · unfold hop law
    rw [PMF.bind_comm]
    apply PMF.bind_congr_on_support
    intro t _
    let g := W.hybrid gen n b (coalitionBits A) (j+1) t
    let take := W.freshRule n (coalitionBits A) j
    let delta := W.openRow n b t (patch (pads gen n t) j [])
    have hm := congrArg (PMF.map g) (uniform_mix (W.count n) n take delta)
    rw [PMF.map_bind] at hm
    refine Eq.trans ?_ hm
    apply PMF.bind_congr_on_support
    intro z _
    rw [PMF.map_comp]
    apply PMF.map_congr_on_support
    intro r _
    exact W.ideal_branch gen b A hj h z t r
  · unfold hop
    have he (z t : Word) : W.trial gen n b (coalitionBits A) j z t =
        W.hybrid gen n b (coalitionBits A) (j+1) t := funext (W.live_branch gen b A h z t)
    simp only [he,PMF.bind_const,law]

/-- Mix over the static sampling state. -/
def experiment (s : Sampler) (n : ℕ) (b : Bool) (j : ℕ) : PMF Word :=
  (uniformList (s.size n)).bind fun state =>
    (W.law gen n b (s.run n state) j).map (packBits state)

def simulate (s : Sampler) (n : ℕ) (b : Bool) (j : ℕ) (z : Word) : ProbComp Word := do
  let state ← sampleList (s.size n)
  let t ← sampleList (W.nodes n * n)
  let r ← sampleList (W.count n * n)
  return packBits state (W.trial gen n b (s.run n state) j z t r)

def LegalAt (s : Sampler) (G : AccessFamily) (n : ℕ) : Prop :=
  ∀ state ∈ (uniformList (s.size n)).support,
    ∃ A : Finset (Fin n), s.run n state = coalitionBits A ∧ ¬G n A

lemma simulate_law (s : Sampler) (hs : LegalAt s G n) (j k : ℕ) (P : PMF Word)
    (he : ∀ A : Finset (Fin n), P.bind (W.hop gen n b (coalitionBits A) j) =
      W.law gen n b (coalitionBits A) k) :
    P.bind (fun z => ProbComp.eval (W.simulate gen s n b j z)) =
      W.experiment gen s n b k := by
  have ht (z : Word) : ProbComp.eval (W.simulate gen s n b j z) =
      (uniformList (s.size n)).bind fun state =>
        (W.hop gen n b (s.run n state) j z).map (packBits state) := by
    simp only [simulate, hop, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
      eval_sampleList, PMF.map_bind, PMF.map_comp, Function.comp_def]
  simp only [ht,experiment]
  rw [PMF.bind_comm]
  apply PMF.bind_congr_on_support
  intro state hstate
  obtain ⟨B,hB,_⟩ := hs state hstate
  rw [hB, ← PMF.map_bind, he]

lemma start (s : Sampler) (hg : Turing.MultiTapeTM.ComputableInPolyTime gen
    Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits) :
    W.experiment gen s n b 0 = (W.dealer gen hg).ensemble s b n := by
  simp only [experiment, law, Dealer.ensemble, dealer, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def, initial, PMF.map, PMF.bind_const]

lemma finish (s : Sampler) (hs : LegalAt s G n) :
    W.experiment gen s n b (W.nodes n) = W.experiment gen s n false (W.nodes n) := by
  apply PMF.bind_congr_on_support
  intro state hstate
  obtain ⟨B,hB,hn⟩ := hs state hstate
  rw [hB]
  have he (t : Word) : W.hybrid gen n b (coalitionBits B) (W.nodes n) t =
      W.hybrid gen n false (coalitionBits B) (W.nodes n) t := funext (W.last gen b B hn t)
  simp only [law,he]

end SSOWF.Yao.Network
