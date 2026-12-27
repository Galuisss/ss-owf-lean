import SSOWF.Average
import Words.Theorem
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-! Both directions of the binary entropy/error comparison, in the finite observation
calculus used by the secret-sharing lower bound. Entropies are in nats. -/

noncomputable section
namespace SSOWF
open Secrets Shannon Finset Real
open scoped Classical

variable {Ω Y : Type} [Fintype Ω] [Nonempty Ω]

def weight (_ : Ω) : ℝ := (Fintype.card Ω : ℝ)⁻¹

lemma weight_pos (x : Ω) : 0 < weight x := by unfold weight; positivity

def entropy (Ω : Type) [Fintype Ω] [Nonempty Ω] :=
  Shannon.finite (weight_pos (Ω := Ω)) univ

omit [Nonempty Ω] in
lemma mass_eq (A : Obs Ω) (x : Ω) :
    mass weight univ A x = ((cell univ A x).card : ℝ) / Fintype.card Ω := by
  simp [mass, weight, div_eq_mul_inv]

lemma mass_bot (x : Ω) : mass weight univ ⊥ x = 1 := by
  rw [mass_eq]
  simp [cell, Fintype.card_ne_zero]

lemma cond_eq (B A : Obs Ω) :
    (entropy Ω).C B A =
      avg fun x => log (mass weight univ A x) - log (mass weight univ (B ⊔ A) x) := by
  unfold Entropy.C entropy
  change ent weight univ (B ⊔ A) - ent weight univ A = _
  rw [chain]
  simp only [loss, weight, avg, ← mul_sum, div_eq_mul_inv, mul_comm]

lemma entropy_eq (A : Obs Ω) :
    (entropy Ω).H A = avg fun x => log (mass weight univ A x)⁻¹ := by
  rw [← Entropy.C_bot, cond_eq]
  simp [mass_bot]

lemma entropy_le_card (A : Obs Ω) :
    (entropy Ω).H A ≤ log (Fintype.card Ω) := by
  rw [entropy_eq]
  apply avg_le
  intro x
  have h : 0 < (cell univ A x).card := card_pos.mpr ⟨x,mem_cell (mem_univ x) _⟩
  rw [mass_eq, inv_div]
  exact log_le_log (by positivity) (div_le_self (by positivity) (by exact_mod_cast h))

lemma entropy_bit (b : Ω → Bool) :
    (entropy Ω).H (observe b) = binEntropy (avg (fun x => flag (b x = true))) := by
  let p := avg (fun x => flag (b x = true))
  have hm (x : Ω) : mass weight univ (observe b) x =
      avg fun i => flag (b i = b x) := by
    rw [mass_eq, avg_flag]
    congr 3
    ext i
    simp [cell, eq_comm]
  have hf : avg (fun x => flag (b x = false)) = 1 - p := by
    have e : (fun x => flag (b x = false)) = fun x => 1 - flag (b x = true) := by
      funext x
      cases b x <;> simp
    rw [e, avg_sub, avg_const]
  rw [entropy_eq]
  calc
    _ = avg (fun x => flag (b x = true) * log p⁻¹ +
        flag (b x = false) * log (1 - p)⁻¹) := by
      apply avg_congr
      intro x
      rw [hm]
      cases b x
      · rw [hf]; simp
      · simp [p]
    _ = _ := by
      rw [avg_add, avg_mul_right, avg_mul_right, hf]
      rfl

/-- For a bit, the error flag and the predicted bit determine the true bit. -/
lemma fano (b : Ω → Bool) (A : Obs Ω) (g : Ω → Bool)
    (hg : ∀ x x', same A x x' → g x = g x') :
    (entropy Ω).C (observe b) A ≤ binEntropy (avg fun x => flag (g x ≠ b x)) := by
  let e (x : Ω) := decide (g x ≠ b x)
  have h : observe b ⊔ A ≤ observe e ⊔ A := by
    apply Setoid.le_def.mpr
    intro x x' he
    change same (observe e ⊔ A) x x' at he
    change same (observe b ⊔ A) x x'
    simp only [same_sup, same_observe, e] at he ⊢
    refine ⟨?_, he.2⟩
    have eq := hg _ _ he.2
    have h' := he.1
    rw [eq] at h'
    revert h'
    cases g x' <;> cases b x <;> cases b x' <;> simp
  calc
    _ ≤ (entropy Ω).C (observe e) A :=
      by unfold Entropy.C; linarith [(entropy Ω).mono h]
    _ ≤ _ := ((entropy Ω).C_le _ _).trans_eq (by simp [entropy_bit, e])
/-- On a finite sample space the decoder may use the most frequent bit in each fiber. -/
def vote (b : Ω → Bool) (f : Ω → Y) (y : Y) : Bool :=
  decide ((univ.filter fun i => f i = y ∧ b i = false).card ≤
    (univ.filter fun i => f i = y ∧ b i = true).card)

omit [Nonempty Ω] in
lemma minority (b : Ω → Bool) (f : Ω → Y) (x : Ω) (h : vote b f (f x) ≠ b x) :
    2 * (cell univ (observe b ⊔ observe f) x).card ≤ (cell univ (observe f) x).card := by
  let S (v : Bool) := univ.filter (fun i => f i = f x ∧ b i = v)
  have eq : cell univ (observe b ⊔ observe f) x = S (b x) := by
    ext i
    simp [cell, S, eq_comm, and_comm]
  have hd : Disjoint (S false) (S true) := by
    simp [S, disjoint_left]
    tauto
  have hu : cell univ (observe f) x = S false ∪ S true := by
    ext i
    cases hi : b i <;> simp [S, cell, hi] <;> exact eq_comm
  rw [eq, hu, card_union_of_disjoint hd]
  change decide ((S false).card ≤ (S true).card) ≠ b x at h
  revert h
  cases b x <;> simp <;> omega

lemma vote_error (b : Ω → Bool) (f : Ω → Y) :
    log 2 * avg (fun x => flag (vote b f (f x) ≠ b x)) ≤
      (entropy Ω).C (observe b) (observe f) := by
  rw [cond_eq, ← avg_mul]
  apply avg_mono
  intro x
  have hp := positive weight_pos (observe b ⊔ observe f) (mem_univ x)
  by_cases h : vote b f (f x) ≠ b x
  · rw [flag_true h, mul_one, le_sub_iff_add_le, ← log_mul (by norm_num) hp.ne']
    apply log_le_log (by positivity)
    rw [mass_eq, mass_eq, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast minority b f x h
  · rw [flag_false h, mul_zero, sub_nonneg]
    apply log_le_log hp
    rw [mass_eq, mass_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (cell_mono (Subset.refl _) le_sup_right x))) (by positivity)

end SSOWF
