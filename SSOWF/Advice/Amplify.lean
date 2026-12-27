import SSOWF.Advice.Trials
import CslibFrontier.Crypto.Negligible.InversePolynomial

/-! Amplification against polynomial advice using the finite direct product bound of
CSLib Frontier. The advice is shifted by one with the block length. -/

noncomputable section
namespace SSOWF.Advice
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter OneWayAmplification
open scoped NNReal

variable {f : Word → Word} {q L : ℕ → ℕ}

lemma normalize (hf : ComputableInPolyTime f encBits encBits) (hw : weakAt f q) :
    ∃ g : Word → Word, ∃ outLen : ℕ → ℕ, ComputableInPolyTime g encBits encBits ∧
      ComputableInPolyTime outLen encUnary encUnary ∧ (∀ x, (g x).length = outLen x.length) ∧
      weakAt g q := by
  obtain ⟨c,d,h⟩ := hf.polyBounded_length.exists_le
  let b (n : ℕ) := c * (n+1)^d
  have hb : ComputableInPolyTime b encUnary encUnary := by realize_ppt [b]
  refine ⟨OneWayNormalization.normalize f b, fun n => 2*b n + 1,
    OneWayNormalization.computableInPolyTime_normalize hf hb, by realize_ppt,
    fun x => BitString.length_padWord (h x), ?_⟩
  intro I hI
  obtain ⟨a,P,ha,hp,hI⟩ := hI
  let J : Inverter := fun n y => I n (BitString.padWord (b n) y)
  have hj : Advised encBits J := by
    refine ⟨a,fun v => P (v.1,BitString.padWord (b v.1.1) v.2),ha,?_,fun n y => hI _ _⟩
    exact hp.preprocess (by realize_ppt [encAdvisedInput, encAdvisedInputWith])
  filter_upwards [hw J hj] with n hn
  exact le_trans (NNReal.coe_le_coe.mpr (OneWayNormalization.inversion_le f b I n)) hn

lemma parallel_negligible (hf : ComputableInPolyTime f encBits encBits)
    (hl : ComputableInPolyTime L encUnary encUnary) (hlen : ∀ x, (f x).length = L x.length)
    (hq : ComputableInPolyTime q encUnary encUnary) (hq0 : ∀ n, 0 < q n)
    (hw : weakAt f q) (I : Inverter) (hi : Advised encBits I) :
    Negligible (familySucc (productLen q) (productCore q f) I) := by
  obtain ⟨a,c,d,M,ha,hM,hlaw⟩ := seeded hi
  apply negligible_iff_eventually_le_inv_pow.mpr
  intro k
  let p := fun n : ℕ => (n+1)^k
  have hp : ComputableInPolyTime p encUnary encUnary := by realize_ppt [p]
  have hp0 : ∀ n, 0 < p n := fun n => Nat.pow_pos (Nat.succ_pos n)
  have htrial := hw _ (trials hf hq hp hl ha hM c d)
  have hgeo := (negligible_geometric (by norm_num : (1/2 : ℝ≥0) < 1)).eventually_le_inv_polynomial
    ((PolynomiallyBounded.id.add (.const 1)).pow k) hp0
  filter_upwards [(tendsto_add_atTop_nat 1).eventually htrial, hgeo,
    eventually_ge_atTop (1:ℕ)] with n hn hsmall hn1
  have ham := familyInversion_parallelCore_of_reduction_le (A := I) (p := p)
    (evalA := plug M a) (q := q) (cA := c) (dA := d)
    hlen n (hq0 _) (hp0 n) (fun v => hlaw v.1 v.2) hn
  have hg : (1/2 : ℝ)^n ≤ 1 / ((p n : ℕ) : ℝ) := by exact_mod_cast hsmall
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one]
  refine ham.trans (le_trans (b := 1 / ((p n : ℕ) : ℝ)) ?_ ?_)
  · rw [pow_succ]
    linarith [show (1:ℝ) / (2 * ((p n : ℕ) : ℝ)) = 1 / ((p n : ℕ) : ℝ) / 2 by ring]
  · apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ n) k

theorem amplify (hf : ComputableInPolyTime f encBits encBits)
    (hq : ComputableInPolyTime q encUnary encUnary) (hq0 : ∀ n, 0 < q n)
    (hw : weakAt f q) : ∃ g, NonuniformOneWay g := by
  obtain ⟨g,L,hg,hl,hlen,hgweak⟩ := normalize hf hw
  refine ⟨_, reindex_strong (productCore q g) (m := productLen q)
    (by realize_ppt [productLen, blocks]) ?_ ?_
    (parallel_negligible hg hl hlen hq hq0 hgweak)⟩
  · intro n
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.mul_pos (by decide)
      (hq0 _)) (Nat.succ_pos n))
  · realize_ppt [productCore, parallelCore, blocks]

end SSOWF.Advice
