import SSOWF.Linear.Selectors
import SSOWF.Padding

/-! The shared selector is public in both tests. The guard and unused positions are
absent. The seed remains exactly the uniform tape for the smaller witness. -/

namespace SSOWF.Linear
open Secrets Filter Turing.MultiTapeTM

def common (n : ℕ) : Finset (Fin n) :=
  if h : 4 ≤ n then {selector h} else ∅

def sample (negative : Bool) (n : ℕ) (s : Bits (seedLen (size n))) : Finset (Fin n) :=
  if h : 4 ≤ n then
    (if negative then sampleNeg (size n) s else samplePos (size n) s).map (emb h)
  else if negative then ∅ else Finset.univ

abbrev pos := sample false
abbrev neg := sample true

def draw (negative : Bool) (p : ℕ × List Bool) : List Bool :=
  (List.range p.1).map fun i =>
    if 4 ≤ p.1 then
      (Separator.draw negative (size p.1,p.2)).getD i false || (i == p.1-2)
    else !negative

theorem draw_time (negative : Bool) :
    ComputableInPolyTime (draw negative) (encProd encUnary encBits) encBits := by
  have h := Separator.draw_time negative
  unfold draw
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · polytime
  · polytime

theorem draw_bits (negative : Bool) (n : ℕ) (s : Bits (seedLen (size n))) :
    draw negative (n,List.ofFn s) = coalitionBits (sample negative n s ∪ common n) := by
  unfold draw coalitionBits
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  by_cases hn : 4 ≤ n
  · simp only [sample,common,ite_eq_left hn,Separator.draw_bits,dite_eq_left hn]
    rw [Bool.eq_iff_iff,Bool.or_eq_true,coalitionBits_read,beq_iff_eq,decide_eq_true_eq,
      Finset.mem_union,Finset.mem_map,Finset.mem_singleton]
    simp only [Fin.ext_iff,selector,emb,Fin.castLEEmb_apply,Fin.val_castLE,samplePos,sampleNeg]
  · cases negative <;> simp [sample,common,hn]

def sampler : Sampler where
  size n := seedLen (size n)
  run n s := draw true (n,s)
  size_time := seedLen_polyTime.comp size_time
  run_time := draw_time true

theorem run (n : ℕ) (s : Bits (sampler.size n)) :
    sampler.run n (List.ofFn s) = coalitionBits (neg n s ∪ common n) :=
  draw_bits true n s

theorem accepts (n : ℕ) (hn : 0 < n) (s : Bits (sampler.size n)) :
    witness n (pos n s ∪ common n) := by
  by_cases h : 4 ≤ n
  · unfold pos sample common
    rw [dite_eq_left h,dite_eq_left h,lifted_iff]
    exact samplePos_authorized _ _ (size_pos n)
  · rw [small (not_le.mp h) hn]
    simp [pos,sample,common,h]

theorem rejects (n : ℕ) (s : Bits (sampler.size n)) :
    ¬ witness n (neg n s ∪ common n) := by
  by_cases h : 4 ≤ n
  · unfold neg sample common
    rw [dite_eq_left h,dite_eq_left h,lifted_iff]
    exact sampleNeg_unauthorized _ _
  by_cases hn : n = 0
  · subst n
    simp [witness,generate]
  · rw [small (not_le.mp h) (Nat.pos_of_ne_zero hn)]
    intro hall
    have hi := hall ⟨0,Nat.pos_of_ne_zero hn⟩
    simp [neg,sample,common,h] at hi

theorem samples : ∀ᶠ n in atTop,
    Samples (family (aOf (size n)) (kOf (size n))) (pos n) (neg n) := by
  filter_upwards [eventually_ge_atTop 4,size_tendsto.eventually sampleWords] with n hn hs
  obtain ⟨e,d,hd⟩ := hs
  refine ⟨e.trans (emb hn),d,?_⟩
  intro t
  obtain ⟨hp,hq⟩ := hd t
  simp only [pos,neg,sample,dite_eq_left hn,Bool.false_eq_true,ite_false,ite_true]
  rw [hp]
  exact ⟨by rw [Finset.map_map],by rw [← Finset.map_map]; exact Finset.map_subset_map.mpr hq⟩

def signedWitness : Padded witness where
  size := size
  grows := size_tendsto
  deep := kOf_grows.comp size_tendsto
  capped := Eventually.of_forall fun _ => le_rfl
  lower := ⟨12,size_lower⟩
  sampler := sampler
  common := common
  pos := pos
  neg := neg
  run := Eventually.of_forall run
  accepts := (eventually_gt_atTop 0).mono fun n hn => accepts n hn
  rejects := Eventually.of_forall rejects
  samples := samples

end SSOWF.Linear
