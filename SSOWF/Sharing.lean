import SSOWF.Tapes
import SSOWF.Circuit.Model
import SSOWF.Gap
import CslibFrontier.Tactic.RealizePPT

/-! Uniform computational bit sharing on the diagonal (security parameter = party count).
Public data and each share may have variable length. Independent dealer coins are fresh
after the adversary has chosen the coalition. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped Topology NNReal

abbrev AccessFamily := ∀ n : ℕ, Finset (Fin n) → Prop
abbrev Transcript := Word × List Word
abbrev encTranscript := encProd encBits (encList encBits)
abbrev packBits (a b : Word) := encProd encBits encBits (a,b)

/-- Mask unobserved positions with the empty word. The coalition is known separately. -/
def showTo (n : ℕ) (A : Word) (d : Transcript) : Word :=
  encTranscript (d.1, (List.range n).map fun i =>
    if A.getD i false then d.2.getD i [] else [])

lemma showTo_time :
    ComputableInPolyTime (fun p : ℕ × Word × Transcript => showTo p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits encTranscript)) encBits := by
  unfold showTo encTranscript
  polytime

lemma showTo_iff {n : ℕ} (A : Finset (Fin n)) (d e : Transcript) :
    showTo n (coalitionBits A) d = showTo n (coalitionBits A) e ↔
      (∀ i ∈ A, d.2.getD i.val [] = e.2.getD i.val []) ∧ d.1 = e.1 := by
  simp only [showTo, Function.Embedding.apply_eq_iff_eq, Prod.mk.injEq, List.map_inj_left,
    List.mem_range]
  constructor
  · rintro ⟨he,h⟩
    refine ⟨fun i hi => ?_,he⟩
    simpa only [(coalitionBits_fin A i).mpr hi, ite_true] using h i.val i.isLt
  · rintro ⟨h,he⟩
    refine ⟨he,fun i hi => ?_⟩
    split
    · next hm => exact h ⟨i,hi⟩ ((coalitionBits_fin A ⟨i,hi⟩).mp hm)
    · rfl

structure Dealer where
  coins : ℕ → ℕ
  share : ℕ → Bool → Word → Transcript
  coins_time : ComputableInPolyTime coins encUnary encUnary
  share_time : ComputableInPolyTime (fun p : ℕ × Bool × Word => share p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBool encBits)) encTranscript
  length : ∀ n b r, r.length = coins n → (share n b r).2.length = n

/-- A deterministic polynomial-time sampler with a private uniform tape. -/
structure Sampler where
  size : ℕ → ℕ
  run : ℕ → Word → Word
  size_time : ComputableInPolyTime size encUnary encUnary
  run_time : ComputableInPolyTime (fun p : ℕ × Word => run p.1 p.2)
    (encProd encUnary encBits) encBits

def Sampler.Legal (s : Sampler) (G : AccessFamily) : Prop :=
  ∀ᶠ n in atTop, ∀ t : Bits (s.size n), ∃ A : Finset (Fin n),
    s.run n (List.ofFn t) = coalitionBits A ∧ ¬ G n A

namespace Dealer

variable (d : Dealer)

abbrev Input (n : ℕ) := Bool × Bits (d.coins n)

def view {n : ℕ} (A : Finset (Fin n)) (x : d.Input n) : Word :=
  showTo n (coalitionBits A) (d.share n x.1 (List.ofFn x.2))

lemma joint_view (n : ℕ) : JointView (d.view (n := n)) := by
  let out := fun x : d.Input n => d.share n x.1 (List.ofFn x.2)
  refine ⟨observe (fun x => (out x).1), fun i => observe (fun x =>
    (out x).2.getD i.val []), fun A => ?_⟩
  apply Setoid.ext
  intro x x'
  change same (observe (d.view A)) x x' ↔ same (_ ⊔ _) x x'
  simp only [same_observe, same_sup, same_join]
  exact showTo_iff A (out x) (out x')

/-- The sampler retains its complete state. The bit is fixed independently in each game. -/
def ensemble (s : Sampler) (b : Bool) (n : ℕ) : PMF Word :=
  (BitString.uniformList (s.size n)).bind fun t =>
    (BitString.uniformList (d.coins n)).map fun r =>
      packBits t (showTo n (s.run n t) (d.share n b r))

def Private (G : AccessFamily) : Prop :=
  ∀ s : Sampler, s.Legal G →
    ComputationallyIndistinguishable (d.ensemble s false) (d.ensemble s true)

/-- Reconstruction sees the coalition and exactly its view. Its coins are internal to R. -/
def Correct (G : AccessFamily) : Prop :=
  ∃ R : Distinguisher, IsPPT encBool R ∧ ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
    ∀ᶠ n in atTop, ∀ A, G n A → ∀ b : Bool,
      avg (fun r : Bits (d.coins n) =>
        (ProbComp.eval (R n (packBits (coalitionBits A) (d.view A (b,r)))) (!b)).toReal) ≤ ε n

/-- Unbounded reconstruction with uniformly vanishing mean error on a fair bit. -/
def Decodes (G : AccessFamily) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ A, G n A →
    ∃ g : Word → Bool, avg (fun x : d.Input n => flag (g (d.view A x) ≠ x.1)) ≤ ε n

lemma correct_decodes {G : AccessFamily} (h : d.Correct G) : d.Decodes G := by
  obtain ⟨R, _, ε, he, hR⟩ := h
  have ht : Tendsto (fun n => (ε n : ℝ)) atTop (𝓝 0) := by
    simpa using negligible_iff_coe.mp he 0
  refine ⟨fun n => 2 * ε n, by simpa using ht.const_mul 2, ?_⟩
  filter_upwards [hR] with n hn
  intro A ha
  let p := fun y => ProbComp.eval (R n (packBits (coalitionBits A) y))
  let g := fun y => decide ((1:ℝ)/2 ≤ (p y true).toReal)
  have hh (b : Bool) (y : Word) : flag (g y ≠ b) ≤ 2 * (p y (!b)).toReal := by
    by_cases hgb : g y ≠ b
    · rw [flag_true hgb]
      cases b
      · simp only [g, ne_eq, Bool.not_eq_false, decide_eq_true_eq] at hgb
        simp only [Bool.not_false]
        linarith
      · simp only [g, ne_eq, decide_eq_true_eq, not_le] at hgb
        rw [Bool.not_true, PMF.toReal_false_eq_one_sub]
        linarith
    · rw [flag_false hgb]
      positivity
  refine ⟨g, ?_⟩
  rw [avg_prod]
  apply avg_le
  intro b
  apply (avg_mono fun r => hh b (d.view A (b,r))).trans
  rw [avg_mul]
  exact mul_le_mul_of_nonneg_left (hn A ha b) (by norm_num)

end Dealer

def Sharing (G : AccessFamily) : Prop := ∃ d : Dealer, d.Correct G ∧ d.Private G
def CSS (C : AccessFamily → Prop) : Prop := ∀ G, C G → Sharing G

def IsMonotoneP (G : AccessFamily) : Prop :=
  (∀ n, Monotone (G n)) ∧ ∃ f : ℕ × Word → Bool,
    ComputableInPolyTime f (encProd encUnary encBits) encBool ∧
    ∀ n A, f (n, coalitionBits A) = true ↔ G n A

theorem mp_sub_monoP {G : AccessFamily} (h : IsMP G) : IsMonotoneP G :=
  ⟨h.monotone,h.polyTime⟩

end SSOWF
