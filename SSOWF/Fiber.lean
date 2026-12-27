import SSOWF.Search

/-! Uniform finite reduction from recovering a bit to solving a hashed preimage task.
The choice of a cutoff inside each fiber occurs only in the proof. -/

noncomputable section
namespace SSOWF.PrefixHash
open Secrets Cslib Cslib.Probability

def indexWidth (m : ℕ) := Nat.log 2 m + 1
def index (m : ℕ) (u : Word) := BitString.boundedBinaryValue m u
def choices (m : ℕ) := Fintype.card (Bits (indexWidth m))

lemma index_exists {j m : ℕ} (hj : j ≤ m) :
    ∃ u : Bits (indexWidth m), index m (List.ofFn u) = j := by
  obtain ⟨u,hu⟩ := BitString.exists_binaryValue_eq (t := indexWidth m)
    (hj.trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) m))
  exact ⟨u, by rw [index, BitString.boundedBinaryValue_eq, hu, min_eq_right hj]⟩

lemma choices_le (m : ℕ) : choices m ≤ 2 * (m + 1) := by
  rw [show choices m = 2^indexWidth m by simp [choices, Bits], indexWidth, pow_succ']
  by_cases hm : m = 0
  · simp [hm]
  exact Nat.mul_le_mul_left _ ((Nat.pow_log_le_self 2 hm).trans (Nat.le_succ _))

variable (m : ℕ) (f : Word → Word) (p : Pick) (budget : Word → ℕ)

def miss (y a : Word) (j : ℕ) (z : Word) : ℝ :=
  avg fun c : Bits (budget y) =>
    flag (test m f p y a j z (List.ofFn c) = false)

def lossAt (x : Bits m) (a : Word) (j : ℕ) : ℝ :=
  miss m f p budget (f (List.ofFn x)) a j (digest m j a (List.ofFn x))

def loss (x : Bits m) : ℝ :=
  avg fun a : Bits (m*m) => avg fun u : Bits (indexWidth m) =>
    lossAt m f p budget x (List.ofFn a) (index m (List.ofFn u))

def predLoss (y : Word) (b : Bool) : ℝ :=
  avg fun a : Bits (m*m) => avg fun z : Bits m =>
    avg fun c : Bits (budget y) =>
      flag (guess m f p y (List.ofFn a) (List.ofFn z) (List.ofFn c) ≠ b)

lemma miss_le (x : Bits m) {j : ℕ} (hj : j ≤ m) :
    avg (fun a : Bits (m*m) => lossAt m f p budget x (List.ofFn a) j) ≤
      choices m * loss m f p budget x := by
  obtain ⟨u,rfl⟩ := index_exists hj
  rw [loss, ← avg_mul]
  apply avg_mono
  intro a
  exact at_most_sum (f := fun v : Bits (indexWidth m) =>
    lossAt m f p budget x (List.ofFn a) (index m (List.ofFn v)))
    (fun _ => avg_nonneg fun _ => flag_nonneg _) u

lemma miss_random (y : Word) [Nonempty (Fiber m f y)] {j : ℕ} (hj : j ≤ m)
    (hsize : j = 0 ∨ 64 * 2^j ≤ Fintype.card (Fiber m f y)) :
    avg (fun a : Bits (m*m) => avg fun z : Bits m =>
      miss m f p budget y (List.ofFn a) j ((List.ofFn z).take j)) ≤
    avg (fun i : Fiber m f y => avg fun a : Bits (m*m) =>
      lossAt m f p budget i.val (List.ofFn a) j) + 1/16 := by
  have h := replace (U := Fiber m f y) Subtype.val Subtype.val_injective hj hsize
    (fun a z => (BitString.uniformList (budget y)).map fun c => !(test m f p y a j z c))
  have hn (b : Bool) : ((!b) = true) ↔ b = false := by cases b <;> simp
  simp only [tape_map_avg, hn] at h
  apply h.trans
  refine add_le_add ?_ le_rfl
  apply le_of_eq
  apply avg_congr
  intro i
  unfold lossAt
  rw [i.property]
  rfl

lemma fiber_bound (y : Word) (b : Bool) [Nonempty (Fiber m f y)] :
    predLoss m f p budget y b ≤
      choices m * avg (fun i : Fiber m f y => loss m f p budget i.val) + 1/16 +
      128 * avg (fun i : Fiber m f y => wrong b i.val) := by
  have hu : Fintype.card (Fiber m f y) ≤ 2^m := by
    apply (Fintype.card_subtype_le (α := Bits m) _).trans
    simp [Bits]
  obtain ⟨j,hj,hcount,hsize⟩ := cutoff Fintype.card_pos hu
  let trial := fun a : Bits (m*m) => avg fun z : Bits m =>
    miss m f p budget y (List.ofFn a) j ((List.ofFn z).take j)
  let noise := 128 * avg (fun i : Fiber m f y => wrong b i.val)
  calc
    _ ≤ avg (fun a => trial a + noise) := by
      apply avg_mono
      intro a
      apply le_trans _ (add_le_add le_rfl (bad_avg hj f y (List.ofFn a) b
        List.length_ofFn hcount))
      unfold trial
      rw [← avg_add]
      apply avg_mono
      intro z
      unfold miss
      exact (avg_mono (fun c : Bits (budget y) => guess_bound hj f p y (List.ofFn a)
        (List.ofFn z) (List.ofFn c) b)).trans_eq (by rw [avg_add, avg_const])
    _ ≤ _ := by
      rw [avg_add, avg_const]
      apply add_le_add _ le_rfl
      apply (miss_random m f p budget y hj hsize).trans
      apply add_le_add _ le_rfl
      rw [← avg_mul]
      exact avg_mono fun i => miss_le m f p budget i.val hj

lemma pred_triangle (y : Word) (b b' : Bool) :
    predLoss m f p budget y b ≤ predLoss m f p budget y b' + flag (b' ≠ b) := by
  by_cases h : b' = b
  · subst b'
    simp
  · rw [flag_true h]
    exact le_add_of_nonneg_of_le (avg_nonneg fun _ => avg_nonneg fun _ =>
      avg_nonneg fun _ => flag_nonneg _)
      (avg_le fun _ => avg_le fun _ => avg_le fun _ => flag_le_one _)

/-- Averaging over the image fibers removes the adaptive choice of digest length. -/
theorem reduction (g : Word → Bool) :
    avg (fun x : Bits m => predLoss m f p budget (f (List.ofFn x)) ((List.ofFn x).headD false)) ≤
      choices m * avg (loss m f p budget) + 1/16 +
        129 * avg (fun x : Bits m => wrong (g (f (List.ofFn x))) x) := by
  let Y := fun x : Bits m => f (List.ofFn x)
  let err := fun x : Bits m => wrong (g (Y x)) x
  have he : avg (fun x => predLoss m f p budget (Y x) (g (Y x))) ≤
      avg (fun x => choices m * loss m f p budget x + 1/16 + 128 * err x) := by
    apply avg_fiberwise Y
    intro y hne
    have h : Nonempty (Fiber m f y) := hne
    have hy (i : {x // Y x = y}) : Y i.val = y := i.property
    simp only [err, hy, avg_const, avg_add, avg_mul]
    exact fiber_bound m f p budget y (g y)
  have hh := avg_mono (fun x : Bits m =>
    pred_triangle m f p budget (Y x) ((List.ofFn x).headD false) (g (Y x)))
  rw [avg_add] at hh
  simp only [avg_add, avg_mul, avg_const] at he
  change _ ≤ _ + avg err at hh
  change _ ≤ _ + 129 * avg err
  change avg (fun x : Bits m => predLoss m f p budget (Y x) ((List.ofFn x).headD false)) ≤ _
  linarith

end SSOWF.PrefixHash
