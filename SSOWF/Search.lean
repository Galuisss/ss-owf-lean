import Words.Sampling
import SSOWF.Hashing

/-! A verified search over digest lengths. The trials reuse the same matrix, digest
stream and private tape. Only one marginal distribution will be needed. -/

noncomputable section
namespace SSOWF.PrefixHash
open Secrets Cslib Cslib.Probability Finset

/-- Input order is image, matrix, length, digest, private tape. -/
abbrev Pick := Word → Word → ℕ → Word → Word → Word

def valid (m : ℕ) (f : Word → Word) (y a : Word) (j : ℕ) (z w : Word) : Bool :=
  (w.length == m) && (f w == y) && (digest m j a w == z)

lemma valid_iff {m : ℕ} {f : Word → Word} {y a z w : Word} {j : ℕ} :
    valid m f y a j z w = true ↔ w.length = m ∧ f w = y ∧ digest m j a w = z := by
  simp only [valid, Bool.and_eq_true, beq_iff_eq, and_assoc]

def test (m : ℕ) (f : Word → Word) (p : Pick) (y a : Word) (j : ℕ) (z c : Word) : Bool :=
  valid m f y a j z (p y a j z c)

def best (m : ℕ) (f : Word → Word) (p : Pick) (y a z c : Word) : ℕ :=
  Nat.findGreatest (fun j => test m f p y a j (z.take j) c = true) m

def guess (m : ℕ) (f : Word → Word) (p : Pick) (y a z c : Word) : Bool :=
  let k := best m f p y a z c
  (p y a k (z.take k) c).headD false

abbrev Fiber (m : ℕ) (f : Word → Word) (y : Word) :=
  {x : Bits m // f (List.ofFn x) = y}

def wrong (b : Bool) {m : ℕ} (x : Bits m) : ℝ := flag (b ≠ (List.ofFn x).headD false)

/-- Count the inputs with a wrong bit in the chosen prefix bucket. -/
def bad (m : ℕ) (f : Word → Word) (y a : Word) (j : ℕ) (z : Word) (b : Bool) : ℝ :=
  ∑ i : Fiber m f y, wrong b i.val * flag (z = digest m j a (List.ofFn i.val))

lemma bad_nonneg (m : ℕ) (f : Word → Word) (y a : Word) (j : ℕ) (z : Word) (b : Bool) :
    0 ≤ bad m f y a j z b := by
  apply sum_nonneg
  exact fun i _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)

/-- A verified result at any longer prefix also matches this prefix. -/
lemma guess_bound {m j : ℕ} (hj : j ≤ m) (f : Word → Word) (p : Pick)
    (y a z c : Word) (b : Bool) :
    flag (guess m f p y a z c ≠ b) ≤ flag (test m f p y a j (z.take j) c = false) +
      bad m f y a j (z.take j) b := by
  by_cases h : test m f p y a j (z.take j) c = true
  · let k := best m f p y a z c
    let w := p y a k (z.take k) c
    have hk : j ≤ k := Nat.le_findGreatest
      (P := fun i => test m f p y a i (z.take i) c = true) hj h
    have hval : valid m f y a k (z.take k) w = true := Nat.findGreatest_spec
      (P := fun i => test m f p y a i (z.take i) c = true) hj h
    obtain ⟨hl,hy,hz⟩ := valid_iff.mp hval
    have hw := BitString.ofFn_ofList hl
    let i : Fiber m f y := ⟨BitString.ofList m w, by rw [hw,hy]⟩
    apply le_add_of_nonneg_of_le (flag_nonneg _) _
    apply le_trans _ (single_le_sum (f := fun u : Fiber m f y =>
      wrong b u.val * flag (z.take j = digest m j a (List.ofFn u.val)))
      (fun _ _ => mul_nonneg (flag_nonneg _) (flag_nonneg _)) (mem_univ i))
    have ht : z.take j = digest m j a w := by
      rw [← digest_prefix hk, hz, List.take_take, min_eq_left hk]
    change flag (w.headD false ≠ b) ≤ flag (b ≠ (List.ofFn (BitString.ofList m w)).headD false) *
      flag (z.take j = digest m j a (List.ofFn (BitString.ofList m w)))
    rw [hw, flag_true ht, mul_one, ne_comm]
  · have he : test m f p y a j (z.take j) c = false := Bool.eq_false_iff.mpr h
    rw [flag_true he]
    exact (flag_le_one _).trans (le_add_of_nonneg_right (bad_nonneg ..))

lemma bad_avg {m j : ℕ} (hj : j ≤ m) (f : Word → Word) (y a : Word) (b : Bool)
    [Nonempty (Fiber m f y)] (ha : a.length = m*m)
    (hcount : Fintype.card (Fiber m f y) ≤ 128 * 2^j) :
    avg (fun z : Bits m => bad m f y a j ((List.ofFn z).take j) b) ≤
      128 * avg (fun i : Fiber m f y => wrong b i.val) := by
  have one (i : Fiber m f y) :
      avg (fun z : Bits m => flag ((List.ofFn z).take j = digest m j a (List.ofFn i.val))) =
        ((2:ℝ)^j)⁻¹ := by
    rw [avg_take hj (fun w => flag (w = digest m j a (List.ofFn i.val)))]
    have he : digest m j a (List.ofFn i.val) =
        List.ofFn (matrix hj (BitString.ofList (m*m) a) i.val) := by
      rw [← digest_matrix, BitString.ofFn_ofList ha]
    simp only [he, List.ofFn_inj, avg_flag_eq, Bits, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  unfold bad
  rw [avg_sum]
  simp only [avg_mul, one, ← sum_mul]
  have hc : (Fintype.card (Fiber m f y) : ℝ) ≤ 128 * (2:ℝ)^j := by exact_mod_cast hcount
  rw [avg, ← div_eq_mul_inv, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have hsum : 0 ≤ ∑ i : Fiber m f y, wrong b i.val :=
    sum_nonneg fun _ _ => flag_nonneg _
  simpa only [mul_comm, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hc hsum

end SSOWF.PrefixHash
