import SSOWF.Entropy
import SSOWF.Parameters

/-! Transfer of the finite signed entropy bound to arbitrary views on a padded universe. -/

noncomputable section
namespace SSOWF
open Secrets Finset Real Filter
open scoped Classical Topology

variable {Ω Y T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T] [Nonempty T]

/-- The observation is precisely the joint public part and the shares in the coalition. -/
def JointView {n : ℕ} (V : Finset (Fin n) → Ω → Y) : Prop :=
  ∃ (J : Obs Ω) (X : Fin n → Obs Ω), ∀ A, observe (V A) = joinOn X A ⊔ J

/-- A sampling representation of the two promises. Additional negative-side shares
can only lower the residual entropy. -/
def Samples (W : Words) {n : ℕ} (P N : T → Finset (Fin n)) : Prop :=
  ∃ (e : W.Party ↪ Fin n) (d : T ≃ W.Seed),
    ∀ t, P t = (W.word (d t)).map e ∧ (W.word (d t))ᶜ.map e ⊆ N t

omit [Nonempty T] in
lemma gap_transfer {n a k : ℕ} {P N : T → Finset (Fin n)}
    {V : Finset (Fin n) → Ω → Y} (hv : JointView V) (b : Ω → Bool)
    (ha : 1 ≤ a) (hs : Samples (family a k) P N) {D : ℝ}
    (hd : log (Fintype.card Ω) ≤ D) (hD : D ≤ denom a k) :
    avg (fun t => (entropy Ω).C (observe b) (observe (V (N t)))) -
      avg (fun t => (entropy Ω).C (observe b) (observe (V (P t)))) ≤
        factor a k * (log 2 + 1) := by
  obtain ⟨J, X, hview⟩ := hv
  obtain ⟨e, d, hp⟩ := hs
  let E := entropy Ω
  let S := observe b
  let W := family a k
  have hD0 : 0 ≤ D := le_trans (log_nonneg (by exact_mod_cast Fintype.card_pos (α := Ω))) hd
  have hbudget : E.Budget (X ∘ e) J D :=
    E.budget_entropy _ (fun i => (entropy_le_card _).trans hd)
  have hgap := lemma_three a k ha _ weight_pos univ S (X ∘ e) J D hD0 hbudget
  have hlog : E.C S J ≤ log 2 :=
    (E.C_le _ _).trans (by rw [show E.H S = _ from entropy_bit b]; exact binEntropy_le_log_two)
  rw [← avg_sub]
  apply le_trans _ (hgap.trans (mul_le_mul_of_nonneg_left (add_le_add hlog
    (div_le_one_of_le₀ hD (by unfold denom; positivity))) (by unfold factor; positivity)))
  unfold gap
  rw [← avg_equiv d]
  apply avg_mono
  intro t
  rw [hview, hview, (hp t).1, join_map]
  refine sub_le_sub ?_ le_rfl
  apply E.C_anti
  refine sup_le_sup ?_ le_rfl
  rw [← join_map]
  exact join_mono (hp t).2

/-- A decoder with small error exists also for the sampled negative coalition.
It may depend on the retained seed and it is computationally unbounded. -/
theorem negative_error {n a k : ℕ} {P N : T → Finset (Fin n)}
    {V : Finset (Fin n) → Ω → Y} (hv : JointView V) (b : Ω → Bool)
    (ha : 1 ≤ a) (hs : Samples (family a k) P N) {D : ℝ}
    (hd : log (Fintype.card Ω) ≤ D) (hD : D ≤ denom a k)
    {ε : ℝ} (hε : ε ≤ 2⁻¹)
    (hc : ∀ t, ∃ g : Y → Bool, avg (fun x => flag (g (V (P t) x) ≠ b x)) ≤ ε) :
    log 2 * avg (fun t => avg fun x =>
      flag (vote b (V (N t)) (V (N t) x) ≠ b x)) ≤
        binEntropy ε + factor a k * (log 2 + 1) := by
  have hp : avg (fun t => (entropy Ω).C (observe b) (observe (V (P t)))) ≤
      binEntropy ε := by
    apply avg_le
    intro t
    obtain ⟨g,hg⟩ := hc t
    have hnn := avg_nonneg (fun x => flag_nonneg (g (V (P t) x) ≠ b x))
    exact (fano b (observe (V (P t))) (fun x => g (V (P t) x)) (fun _ _ h => congrArg g h)).trans
      (binEntropy_strictMonoOn.monotoneOn ⟨hnn, hg.trans hε⟩ ⟨hnn.trans hg, hε⟩ hg)
  rw [← avg_mul]
  exact (avg_mono (fun t => vote_error b (V (N t)))).trans
    (by linarith [gap_transfer hv b ha hs hd hD])

lemma entropy_cost_tendsto {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    {s k : ℕ → ℕ} (hs : Tendsto s atTop atTop) (hk : ∀ᶠ n in atTop, k n ≤ kOf (s n)) :
    Tendsto (fun n => (binEntropy (ε n) + factor (aOf (s n)) (k n) * (log 2 + 1)) / log 2)
      atTop (𝓝 0) := by
  simpa using (((binEntropy_continuous.tendsto 0).comp he).add
    ((factor_tendsto hs hk).mul_const (log 2 + 1))).div_const (log 2)

end SSOWF
