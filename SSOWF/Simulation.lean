import SSOWF.Core

/-! A strict uniform PPT prediction algorithm. Its only subroutine is the seeded
evaluator of the purported inverter. All lengths, including zero, are searched. -/

noncomputable section
namespace SSOWF.Prediction
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM PrefixHash

variable (F : Prediction)

def predict (c d : ℕ) (E : Evaluator) : Distinguisher := fun n y => do
  let a ← BitString.sampleList (F.width n * F.width n)
  let z ← BitString.sampleList (F.width n)
  let coins ← BitString.sampleList (F.budget c d n y)
  return guess (F.width n) (F.image n) (F.extract E n) y a z coins

def RunsInP (E : Evaluator) : Prop :=
  ComputableInPolyTime (fun q : (ℕ × Word) × Word => E q.1 q.2)
    (encProd (encProd encUnary encBits) encBits) encBits

abbrev Query := ℕ × Word × Word × Word × Word
abbrev encQuery := encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

lemma best_time {E : Evaluator} (he : RunsInP E) :
    ComputableInPolyTime (fun q : Query => best (F.width q.1) (F.image q.1)
      (F.extract E q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encQuery encUnary := by
  have := F.width_time
  have := F.image_time
  have := F.schedule_time
  unfold RunsInP at he
  unfold best encQuery
  refine ComputableInPolyTime.findGreatest (by realize_ppt) ?_
  realize_ppt [test, valid, digest, extract, slice, packet]

lemma guess_time {E : Evaluator} (he : RunsInP E) :
    ComputableInPolyTime (fun q : Query => guess (F.width q.1) (F.image q.1)
      (F.extract E q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) encQuery encBool := by
  have := F.width_time
  have := F.schedule_time
  have := F.best_time he
  unfold RunsInP at he
  realize_ppt [guess, extract, slice, packet]

lemma predict_time (c d : ℕ) {E : Evaluator} (he : RunsInP E) :
    IsPPT encBool (F.predict c d E) := by
  have := F.width_time
  have := F.guess_time he
  realize_ppt [predict, budget]

lemma prob_ne (n : ℕ) (f : Word → Bool) (b : Bool) :
    (((BitString.uniformList n).map f) (!b)).toReal =
      avg (fun x : Bits n => flag (f (List.ofFn x) ≠ b)) := by
  rw [tape_map_avg]
  apply avg_congr
  intro x
  cases f (List.ofFn x) <;> cases b <;> simp

theorem predict_eval (c d : ℕ) (E : Evaluator) (n : ℕ) (y : Word) (b : Bool) :
    (ProbComp.eval (F.predict c d E n y) (!b)).toReal =
      predLoss (F.width n) (F.image n) (F.extract E n) (F.budget c d n) y b := by
  simp only [predict, bind_pure_comp, ProbComp.eval_bind, ProbComp.eval_map,
    BitString.eval_sampleList, tape_bind_avg, prob_ne, predLoss]

theorem predict_bound (c d : ℕ) (E : Evaluator) (n : ℕ) (g : Word → Bool) :
    F.pptError n (F.predict c d E) ≤
      choices (F.width n) *
        avg (loss (F.width n) (F.image n) (F.extract E n) (F.budget c d n)) +
        1/16 + 129 * F.error n g := by
  simp only [pptError, predict_eval]
  exact reduction _ _ _ _ g

end SSOWF.Prediction
