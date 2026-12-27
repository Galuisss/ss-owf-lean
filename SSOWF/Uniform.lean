import SSOWF.Circuit
import SSOWF.Necessity

/-! The two uniform implications and their common single-family strengthening. -/

noncomputable section
namespace SSOWF
open Secrets Cslib.Crypto Filter

/-- This family meets the boundary conditions of an access structure at each
positive party count. Both witnesses are uniform in the scheme. -/
theorem witness_proper (n : ℕ) (hn : 0 < n) :
    ¬witness n ∅ ∧ witness n Finset.univ := by
  let t : Bits (seedLen n) := fun _ => false
  have hm := witness_isMP.monotone n
  exact ⟨fun he => sampleNeg_unauthorized n t (hm (Finset.empty_subset _) he),
    hm (Finset.subset_univ _) (samplePos_authorized n t hn)⟩

def forbidden : Sampler where
  size := seedLen
  run n w := Separator.draw true (n,w)
  size_time := seedLen_polyTime
  run_time := Separator.draw_time true

theorem forbidden_run (n : ℕ) (t : Bits (seedLen n)) :
    forbidden.run n (List.ofFn t) = coalitionBits (sampleNeg n t) :=
  Separator.draw_bits true n (List.ofFn t)

theorem forbidden_all (n : ℕ) (t : Bits (seedLen n)) :
    ∃ A, forbidden.run n (List.ofFn t) = coalitionBits A ∧ ¬witness n A :=
  ⟨sampleNeg n t, forbidden_run n t, sampleNeg_unauthorized n t⟩

def signedWitness : Padded witness where
  size := id
  grows := tendsto_id
  deep := kOf_grows
  capped := Eventually.of_forall fun _ => le_rfl
  lower := ⟨1, Eventually.of_forall fun n => by simp⟩
  common _ := ∅
  sampler := forbidden
  pos := samplePos
  neg := sampleNeg
  run := Eventually.of_forall fun n s => by rw [Finset.union_empty]; exact forbidden_run n s
  accepts := (eventually_gt_atTop 0).mono fun n hn s => by
    rw [Finset.union_empty]; exact samplePos_authorized n s hn
  rejects := Eventually.of_forall fun n s => by
    rw [Finset.union_empty]; exact sampleNeg_unauthorized n s
  samples := sampleWords

/-- Vanishing reconstruction error and privacy for one fixed static sampler suffice. -/
theorem single_sampler (d : Dealer) (hc : d.Decodes witness)
    (hp : ComputationallyIndistinguishable
      (d.ensemble forbidden false) (d.ensemble forbidden true)) : OWF :=
  signedWitness.oneWay d hc hp

theorem witness_implies_owf : Sharing witness → OWF := signedWitness.necessity

theorem theorem_one : ∃ G : AccessFamily, IsMP G ∧ (Sharing G → OWF) :=
  ⟨witness,witness_isMP,witness_implies_owf⟩

theorem css_mP_implies_owf (h : CSS IsMP) : OWF :=
  witness_implies_owf (h witness witness_isMP)

theorem css_monotoneP_implies_owf (h : CSS IsMonotoneP) : OWF :=
  witness_implies_owf (h witness (mp_sub_monoP witness_isMP))

end SSOWF
