import SSOWF.Necessity
import CslibFrontier.Crypto.Computational.Nonuniform.Basic

/-! The advice variant. Only the test or inverter gets advice. -/

noncomputable section
namespace SSOWF
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped NNReal Topology

def Advised {β : Type} (e : β ↪ Word) (A : ℕ → Word → ProbComp β) : Prop :=
  ∃ (a : ℕ → Word) (P : (ℕ × Word) × Word → ProbComp β),
    PolynomiallyBounded (fun n => (a n).length) ∧ IsPPTOn encAdvisedInput e P ∧
    ∀ n y, A n y = P ((n,a n),y)

def AdviceOWF : Prop :=
  ∃ f : Word → Word, NonuniformOneWay f ∧ ∀ x, (f x).length = x.length

namespace Advice

def weakAt (f : Word → Word) (q : ℕ → ℕ) : Prop :=
  ∀ I : Inverter, Advised encBits I → ∀ᶠ n in atTop,
    (Game.succProbability (ProbComp.eval (inversionGame f I n)) : ℝ) ≤ 1 - 1 / ((q n : ℕ) : ℝ)

def familySucc (m : ℕ → ℕ) (f : ℕ → Word → Word) (I : Inverter) (n : ℕ) : ℝ≥0 :=
  Game.succProbability (ProbComp.eval (OneWayReindex.familyInversionGame m f I n))

lemma advised_typed {γ : Type} (e : γ ↪ Word) (a : ℕ → γ)
    (ha : PolynomiallyBounded (fun n => (e (a n)).length))
    (P : (ℕ × γ) × Word → ProbComp Word)
    (hP : IsPPTOn (encAdvisedInputWith e) encBits P) :
    Advised encBits (fun n y => P ((n,a n),y)) := by
  obtain ⟨Q,hQ,h⟩ := hP.exists_factor (words := encAdvisedInput)
    (toWords := fun x => ((x.1.1,e x.1.2),x.2)) (fun _ => rfl)
    (decode := id) (ComputableInPolyTime.of_eq fun _ => rfl) (fun _ => rfl)
  exact ⟨fun n => e (a n),Q,ha,hQ,fun n y => h ((n,a n),y)⟩

abbrev Machine := ((ℕ × Word) × Word) → Word → Word

def Fast (M : Machine) : Prop :=
  ComputableInPolyTime (fun q : ((ℕ × Word) × Word) × Word => M q.1 q.2)
    (encProd encAdvisedInput encBits) encBits

def fixed (M : Machine) (w : Word) : Prediction.Evaluator := fun q => M ((q.1,w),q.2)
def plug (M : Machine) (a : ℕ → Word) : Prediction.Evaluator :=
  fun q => M ((q.1,a q.1),q.2)

lemma cost_bound (c d C D n : ℕ) (w y : Word) (ha : w.length ≤ C * (n+1)^D) :
    c * ((encAdvisedInput ((n,w),y)).length + 1)^d ≤
      c * (4 + 2*C)^d * ((encProd encUnary encBits (n,y)).length + 1)^((D+1)*d) := by
  rw [pow_mul, mul_assoc, ← mul_pow]
  refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)
  simp only [encAdvisedInput, encAdvisedInputWith, length_encProd,
    encUnary_apply, List.length_replicate, encBits_apply]
  let L := 2*n+1+y.length+1
  have hw := ha.trans (Nat.mul_le_mul_left C ((Nat.pow_le_pow_left
    (show n+1 ≤ L by dsimp [L]; omega) D).trans (Nat.pow_le_pow_right
      (by dsimp [L]; omega) (Nat.le_succ D))))
  have hl : L ≤ L^(D+1) := Nat.le_self_pow (by omega) _
  rw [Nat.add_mul, Nat.mul_assoc]
  dsimp [L] at *
  omega

lemma seeded {I : Inverter} (hi : Advised encBits I) :
    ∃ (a : ℕ → Word) (c d : ℕ) (M : Machine),
      PolynomiallyBounded (fun n => (a n).length) ∧ Fast M ∧ Prediction.Realizes I c d (plug M a) := by
  obtain ⟨a,P,ha,hp,hI⟩ := hi
  obtain ⟨C,D,h⟩ := polynomiallyBounded_iff_le.mp ha
  obtain ⟨c,d,M,he,_,hlaw⟩ := hp.exists_total_seeded_evaluator
  refine ⟨a,c * (4+2*C)^d,(D+1)*d,M,ha,he,?_⟩
  intro n y k hk
  rw [hI]
  exact hlaw ((n,a n),y) k ((cost_bound c d C D n (a n) y (h n)).trans hk)

end Advice
end SSOWF
