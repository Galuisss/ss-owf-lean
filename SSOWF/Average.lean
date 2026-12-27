import Words.Block

/-! Uniform finite expectations. All games use independent fair bit tapes. -/

noncomputable section
namespace SSOWF
open Secrets Finset
open scoped Classical

variable {α β : Type} [Fintype α]

def flag (P : Prop) : ℝ := if P then 1 else 0

@[simp] lemma flag_true {P : Prop} (h : P) : flag P = 1 := ite_eq_left h
@[simp] lemma flag_false {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

lemma flag_nonneg (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num
lemma flag_le_one (P : Prop) : flag P ≤ 1 := by unfold flag; split <;> norm_num

lemma flag_not (P : Prop) : flag (¬P) = 1 - flag P := by
  by_cases h : P <;> simp [h]

lemma avg_nonneg {f : α → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun i _ => h i) (by positivity)

lemma avg_le [Nonempty α] {f : α → ℝ} {c : ℝ} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono (g := fun _ => c) h).trans_eq (avg_const c)

lemma avg_congr {f g : α → ℝ} (h : ∀ i, f i = g i) : avg f = avg g :=
  congrArg avg (funext h)

lemma avg_add (f g : α → ℝ) :
    avg (fun i => f i + g i) = avg f + avg g := by
  simp only [avg, sum_add_distrib, add_div]

lemma avg_mul_right (c : ℝ) (f : α → ℝ) :
    avg (fun i => f i * c) = avg f * c := by
  simp only [avg, ← sum_mul, mul_div_right_comm]

lemma avg_sum (s : Finset β) (f : α → β → ℝ) :
    avg (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, avg fun i => f i j := by
  unfold avg
  rw [sum_comm]
  simp only [div_eq_mul_inv, sum_mul]

lemma avg_flag (P : α → Prop) :
    avg (fun i => flag (P i)) = ((univ.filter P).card : ℝ) / Fintype.card α := by
  simp only [avg, flag, sum_boole]

lemma avg_flag_eq (x : α) : avg (fun i => flag (i = x)) = (Fintype.card α : ℝ)⁻¹ := by
  rw [avg_flag, show univ.filter (fun i => i = x) = {x} by ext; simp]
  simp

lemma at_most_sum {f : α → ℝ} (h : ∀ i, 0 ≤ f i) (i : α) :
    f i ≤ (Fintype.card α : ℝ) * avg f := by
  let : Nonempty α := ⟨i⟩
  unfold avg
  rw [mul_div_cancel₀ _ (by positivity)]
  exact single_le_sum (fun j _ => h j) (mem_univ i)

lemma avg_by_fibers [DecidableEq β] {f g : α → ℝ} (Y : α → β)
    (h : ∀ y ∈ univ.image Y,
      ∑ x ∈ univ.filter (fun x => Y x = y), f x ≤
      ∑ x ∈ univ.filter (fun x => Y x = y), g x) : avg f ≤ avg g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hm : ∀ x ∈ (univ : Finset α), Y x ∈ univ.image Y := fun _ hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to hm f, ← sum_fiberwise_of_maps_to hm g]
  exact sum_le_sum h

end SSOWF
