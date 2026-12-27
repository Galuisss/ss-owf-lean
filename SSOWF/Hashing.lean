import SSOWF.Tapes
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-! One shared matrix and one shared target for all prefix lengths.
For analysis only, use a prefix about six bits shorter than the log fiber size. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Probability Cslib.Probability.PMF Real Finset
open scoped Classical

lemma avg_take {j m : ℕ} (hj : j ≤ m) (f : Word → ℝ) :
    avg (fun z : Bits m => f ((List.ofFn z).take j)) =
      avg (fun z : Bits j => f (List.ofFn z)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [tape_add j k (fun w => f (w.take j))]
  simp

lemma avg_fiberwise {X Y : Type} [Fintype X] [DecidableEq Y] {f g : X → ℝ} (y : X → Y)
    (h : ∀ a, ∀ [Nonempty {x // y x = a}],
      avg (fun x : {x // y x = a} => f x.val) ≤ avg (fun x : {x // y x = a} => g x.val)) :
    avg f ≤ avg g := by
  apply avg_by_fibers y
  intro a ha
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha
  let : Nonempty {z // y z = y x} := ⟨⟨x, rfl⟩⟩
  have ht := h (y x)
  unfold avg at ht
  rw [sum_subtype _ (p := fun z => y z = y x) (by simp) f,
    sum_subtype _ (p := fun z => y z = y x) (by simp) g]
  exact (div_le_div_iff_of_pos_right (by positivity)).mp ht

namespace PrefixHash

def digest (m j : ℕ) (A x : Word) : Word :=
  (BitString.LinearHash.wordHash m A x).take j

lemma digest_prefix {j k m : ℕ} (h : j ≤ k) (A x : Word) :
    (digest m k A x).take j = digest m j A x := by
  simp [digest, List.take_take, h]

def matrix {j m : ℕ} (hj : j ≤ m) (A : Bits (m*m)) (x : Bits m) : Bits j :=
  BitString.LinearHash.hash (BitString.block A ∘ Fin.castLE hj) x

lemma digest_matrix {j m : ℕ} (hj : j ≤ m) (A : Bits (m*m)) (x : Bits m) :
    digest m j (List.ofFn A) (List.ofFn x) = List.ofFn (matrix hj A x) := by
  rw [digest, BitString.LinearHash.wordHash_eq_ofFn, BitString.ofList_ofFn]
  apply List.ext_getElem (by simp [hj])
  intro i hi hi'
  rw [List.getElem_take, List.getElem_ofFn, List.getElem_ofFn]
  rfl

lemma universal {j m : ℕ} (hj : j ≤ m) :
    IsTwoUniversal (PMF.uniformOfFintype (Bits (m*m))) (matrix hj) :=
  BitString.LinearHash.isTwoUniversal_block_prefix hj

lemma cutoff {m u : ℕ} (hu : 0 < u) (hm : u ≤ 2^m) :
    ∃ j : ℕ, j ≤ m ∧ u ≤ 128 * 2^j ∧ (j = 0 ∨ 64 * 2^j ≤ u) := by
  let l := Nat.log 2 u
  have hl : 2^l ≤ u := Nat.pow_log_le_self 2 hu.ne'
  have lt : u < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hle : l ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hl.trans hm)
  refine ⟨l-6,by omega,?_,?_⟩
  · apply lt.le.trans
    rw [show 128 = 2^7 by decide, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · by_cases he : l ≤ 6
    · exact Or.inl (by omega)
    · right
      rw [show 64 = 2^6 by decide, ← pow_add, show 6 + (l-6) = l by omega]
      exact hl

private lemma bias (p q : PMF Bool) :
    (q true).toReal ≤ (p true).toReal + dist p q := by
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, toReal_false_eq_one_sub, toReal_false_eq_one_sub,
    show 1 - (p true).toReal - (1 - (q true).toReal) =
      -((p true).toReal - (q true).toReal) by ring, abs_neg]
  linarith [neg_le_abs ((p true).toReal - (q true).toReal)]

/-- Replacement of a true digest by a random target, for any randomized Boolean test. -/
lemma replace {m j : ℕ} {U : Type} [Fintype U] [Nonempty U]
    (x : U → Bits m) (hx : Function.Injective x) (hj : j ≤ m)
    (hsize : j = 0 ∨ 64 * 2^j ≤ Fintype.card U)
    (test : Word → Word → PMF Bool) :
    avg (fun a : Bits (m*m) => avg fun z : Bits m =>
      (test (List.ofFn a) ((List.ofFn z).take j) true).toReal) ≤
    avg (fun i : U => avg fun a : Bits (m*m) =>
      (test (List.ofFn a) (digest m j (List.ofFn a) (List.ofFn (x i))) true).toReal) + 1/16 := by
  rcases hsize with rfl|hs
  · simp only [digest, List.take_zero, avg_const]
    linarith
  have hh : IsTwoUniversal (PMF.uniformOfFintype (Bits (m*m)))
      (fun a i => matrix hj a (x i)) := (universal hj).precompose hx
  have hdist := hh.leftover_hash_of_mass_le (PMF.uniformOfFintype U)
    (fun i => (uniformOfFintype_apply_toReal i).le)
  have hsqrt : sqrt (Fintype.card (Bits j) * (Fintype.card U : ℝ)⁻¹) / 2 ≤ 1/16 := by
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
    rw [sqrt_le_iff, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : 64 * (Fintype.card (Bits j) : ℝ) ≤ Fintype.card U := by
      simp only [Bits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      exact_mod_cast hs
    constructor <;> linarith
  have hb := (dist_bind_le _ _ (fun p : Bits (m*m) × Bits j =>
    test (List.ofFn p.1) (List.ofFn p.2))).trans (hdist.trans hsqrt)
  have ht := (bias _ _).trans (add_le_add le_rfl hb)
  rw [seededHash_eq_bind] at ht
  simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def, uniform_bind_avg] at ht
  simp_rw [digest_matrix hj]
  exact le_trans (le_of_eq (avg_congr fun a => avg_take hj
    (fun t => (test (List.ofFn a) t true).toReal))) ht

end PrefixHash
end SSOWF
