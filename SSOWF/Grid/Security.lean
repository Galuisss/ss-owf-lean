import SSOWF.Grid.Deploy

/-! Transfer the security game along any choice of party counts. The simulation
decodes both public lengths from the padded length. It never evaluates the sequence. -/

noncomputable section
namespace SSOWF.Grid
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

def simulate (D : Test) (q : (ℕ × Word) × Word) : ProbComp Bool :=
  D ((decode q.1.1,q.1.2),convertView (count q.1.1) q.2)

lemma simulate_time {D : Test} (h : IsPPTOn encTest encBool D) :
    IsPPTOn encAdvisedInput encBool (simulate D) := by
  have := convert_time
  unfold encTest at h
  realize_ppt [simulate,encAdvisedInput,encAdvisedInputWith]

variable {G : AccessFamily} (L : Lift G) (d : SSOWF.Dealer)

theorem deploy_with (a : ℕ → Word) (h : ∀ s : SSOWF.Sampler, s.Legal L.H →
    IndistinguishableWithAdvice (fun m => a (decode m).1)
      (d.ensemble s false) (d.ensemble s true)) :
    (deploy d).PrivateWith G a := by
  intro N _ s hs D hD
  have hh := h (L.adapt s) (L.always_legal s) (simulate D) (simulate_time hD)
  apply negligible_of_eventually_le (negligible_index hh N)
  filter_upwards [hs] with k hk
  let p := (k,N k)
  have he (b : Bool) :
      distinguishingGame ((deploy d).ensemble s b p) (fun y => D ((p,a k),y)) =
      distinguishingGame (d.ensemble (L.adapt s) b (index p))
        (fun y => simulate D ((index p,a (decode (index p)).1),y)) := by
    rw [← deploy_ensemble L d s b p hk]
    simp only [distinguishingGame_eq_bind,PMF.monad_bind_eq_bind,PMF.bind_map,
      Function.comp_def,simulate,decode_index,count_index]
    rfl
  exact le_of_eq (congrArg₂ Game.advantage (he false) (he true))

theorem deploy_uniform (h : SSOWF.Sharing L.H) : Sharing G := by
  obtain ⟨d,hc,hp⟩ := h
  exact ⟨deploy d, deploy_correct L d hc, deploy_with L d (fun _ => []) fun s hs =>
    computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mp (hp s hs)⟩

theorem deploy_advice (h : SSOWF.AdviceSharing L.H) : AdviceSharing G := by
  obtain ⟨d,hc,hp⟩ := h
  refine ⟨deploy d, deploy_correct L d hc, fun a ha => deploy_with L d a ?_⟩
  intro s hs
  exact hp s hs (fun m => a (decode m).1) (ha.comp (unary_bound decode_time.fst'))

end SSOWF.Grid
