import SSOWF.Padding

/-! Computational and statistical consequences of separating the paired sample. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Turing.MultiTapeTM Real Filter
open scoped Classical Topology

namespace Padded
variable {G : AccessFamily} (c : Padded G) (d : Dealer)

theorem legal : c.sampler.Legal G := by
  filter_upwards [c.run,c.rejects] with n hr hn
  exact fun t => ⟨c.neg n t ∪ c.common n,hr t,hn t⟩

/-- A statistical decoder can read the state from the framing and use the conditional mode.
No efficiency assertion is made for this decoder. -/
def decideBit (n : ℕ) : Word → Bool :=
  Function.extend (encProd encBits encBits)
    (fun q => vote Prod.fst (d.view (c.neg n (BitString.ofList _ q.1) ∪ c.common n)) q.2)
    (fun _ => false)

lemma decideBit_pack (n : ℕ) (t : Bits (c.sampler.size n)) (y : Word) :
    c.decideBit d n (packBits (List.ofFn t) y) = vote Prod.fst (d.view (c.neg n t ∪ c.common n)) y := by
  rw [decideBit, packBits, Function.Injective.extend_apply (encProd encBits encBits).injective]
  simp only [BitString.ofList_ofFn]

lemma error_eq (n : ℕ) (hr : ∀ t, c.sampler.run n (List.ofFn t) = coalitionBits (c.neg n t ∪ c.common n)) :
    (d.challenge c.sampler).error n (c.decideBit d n) =
      avg (fun t => avg fun x : d.Input n =>
        flag (vote Prod.fst (d.view (c.neg n t ∪ c.common n)) (d.view (c.neg n t ∪ c.common n) x) ≠ x.1)) := by
  rw [Prediction.error, d.split_tape c.sampler n (fun b y => flag (c.decideBit d n y ≠ b))]
  rw [avg_comm]
  apply avg_congr
  intro t
  rw [avg_prod]
  simp only [decideBit_pack, hr, Dealer.view]

lemma input_budget (n : ℕ) : log (Fintype.card (d.Input n)) ≤ (↑(d.coins n + 1) : ℝ) := by
  have hcard : Fintype.card (d.Input n) = 2^(d.coins n + 1) := by
    simp [Dealer.Input, Bits, pow_succ']
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have h : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_of_le_one_right (by positivity) h

lemma joint (n : ℕ) : JointView (fun A => d.view (A ∪ c.common n)) := by
  obtain ⟨J,X,h⟩ := d.joint_view n
  exact ⟨joinOn X (c.common n) ⊔ J,X,fun A => by rw [h,join_union,sup_assoc]⟩

theorem easy (hc : d.Decodes G) : (d.challenge c.sampler).Easy := by
  obtain ⟨ε,he,hrec⟩ := hc
  have hpoly := (unary_bound d.coins_time).add (PolynomiallyBounded.const 1)
  refine ⟨c.decideBit d, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (entropy_cost_tendsto he c.grows c.capped) (Eventually.of_forall fun _ => avg_nonneg fun _ =>
      flag_nonneg _) ?_⟩
  filter_upwards [c.grows.eventually good_parameters,
    dominates hpoly c.grows c.lower c.deep, hrec, c.accepts, c.run, c.samples,
    he.eventually_le_const (show (0:ℝ) < 2⁻¹ by norm_num)] with n hn hd hr ha hrun hs hε
  rw [c.error_eq d n hrun, le_div_iff₀ (log_pos (by norm_num)), mul_comm]
  exact negative_error (c.joint d n) Prod.fst hn.1 hs (input_budget d n) hd hε
    (fun t => hr _ (ha t))

theorem prediction (hc : d.Decodes G) (hp : d.Private G) :
    (d.challenge c.sampler).Easy ∧ (d.challenge c.sampler).Hard :=
  ⟨c.easy d hc, d.hard c.sampler (hp c.sampler c.legal)⟩

end Padded
end SSOWF
