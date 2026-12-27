import SSOWF.Simulation

/-! Coupling the abstract finite loss with the actual CSLib inversion game. -/

noncomputable section
namespace SSOWF.Prediction
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM PrefixHash

variable (F : Prediction)

def Realizes (I : Inverter) (c d : ℕ) (E : Evaluator) : Prop :=
  ∀ n v k, c * ((encProd encUnary encBits (n,v)).length + 1)^d ≤ k →
    ProbComp.eval (I n v) = (BitString.uniformList k).map (E (n,v))

def failOn (I : Inverter) (n : ℕ) (v : Word) : ℝ :=
  (((ProbComp.eval (I n v)).map fun raw => F.core n (raw.take (F.schedule n)) == v) false).toReal

theorem loss_point {I : Inverter} {c d : ℕ} {E : Evaluator} (hE : Realizes I c d E)
    (n : ℕ) (x : Bits (F.width n)) (a : Bits (F.width n * F.width n))
    (j : ℕ) (hj : j ≤ F.width n) :
    lossAt (F.width n) (F.image n) (F.extract E n) (F.budget c d n) x (List.ofFn a) j ≤
      F.failOn I n (packet (F.width n) j (List.ofFn a)
        (digest (F.width n) j (List.ofFn a) (List.ofFn x)) (F.image n (List.ofFn x))) := by
  let y := F.image n (List.ofFn x)
  let z := digest (F.width n) j (List.ofFn a) (List.ofFn x)
  let v := packet (F.width n) j (List.ofFn a) z y
  have hcost := F.budget_ok c d n y (List.ofFn a) j List.length_ofFn hj z
    (List.length_take_le _ _)
  rw [failOn, hE n v _ hcost, PMF.map_comp, tape_map_avg]
  unfold lossAt miss
  apply avg_mono
  intro t
  let raw := (E (n,v) (List.ofFn t)).take (F.schedule n)
  change flag (valid (F.width n) (F.image n) y (List.ofFn a) j z (F.slice n raw) = false) ≤
    flag ((F.core n raw == v) = false)
  by_cases he : F.core n raw = v
  · rw [F.core_sound n raw y (List.ofFn a) z j he, flag_false (by decide : ¬true = false)]
    exact flag_nonneg _
  · rw [flag_true (by simp [he] : (F.core n raw == v) = false)]
    exact flag_le_one _

theorem game_eval (I : Inverter) (n : ℕ) :
    (ProbComp.eval (OneWayReindex.familyInversionGame F.schedule F.core I n) false).toReal =
      avg (fun t : Bits (F.schedule n) => F.failOn I n (F.core n (List.ofFn t))) := by
  simp only [OneWayReindex.familyInversionGame, bind_pure_comp, ProbComp.eval_bind,
    ProbComp.eval_map, BitString.eval_sampleList, tape_bind_avg, failOn]

theorem split_schedule (n : ℕ) (g : Word → ℝ) :
    avg (fun t : Bits (F.schedule n) => g (F.core n (List.ofFn t))) =
      avg (fun x : Bits (F.width n) => avg fun a : Bits (F.width n * F.width n) =>
        avg fun u : Bits (indexWidth (F.width n)) =>
          g (packet (F.width n) (index (F.width n) (List.ofFn u)) (List.ofFn a)
            (digest (F.width n) (index (F.width n) (List.ofFn u)) (List.ofFn a) (List.ofFn x))
            (F.image n (List.ofFn x)))) := by
  let m := F.width n
  change avg (fun t : Bits (n + (m + (m*m + indexWidth m))) => g (F.core n (List.ofFn t))) = _
  rw [tape_add n (m + (m*m + indexWidth m)) (fun w => g (F.core n w))]
  refine Eq.trans ?_ (avg_const (ι := Bits n) _)
  apply avg_congr
  intro r
  rw [tape_add m (m*m + indexWidth m) (fun w => g (F.core n (List.ofFn r ++ w)))]
  apply avg_congr
  intro x
  rw [tape_add (m*m) (indexWidth m) (fun w => g (F.core n (List.ofFn r ++ (List.ofFn x ++ w))))]
  simp only [core_good]
  rfl

theorem loss_game {I : Inverter} {c d : ℕ} {E : Evaluator} (hE : Realizes I c d E) (n : ℕ) :
    avg (loss (F.width n) (F.image n) (F.extract E n) (F.budget c d n)) ≤
      (ProbComp.eval (OneWayReindex.familyInversionGame F.schedule F.core I n) false).toReal := by
  rw [game_eval, split_schedule]
  exact avg_mono fun x => avg_mono fun a => avg_mono fun u =>
    F.loss_point hE n x a _ (BitString.boundedBinaryValue_le _ _)

theorem simulation {I : Inverter} (hI : IsPPT encBits I) :
    ∃ D : Distinguisher, IsPPT encBool D ∧ ∀ n g,
      F.pptError n D ≤ choices (F.width n) *
        (ProbComp.eval (OneWayReindex.familyInversionGame F.schedule F.core I n) false).toReal +
        1/16 + 129 * F.error n g := by
  obtain ⟨c,d,E,he,_,hlaw⟩ := hI.on.exists_total_seeded_evaluator
  have hE : Realizes I c d E := fun n v => hlaw (n,v)
  refine ⟨F.predict c d E, F.predict_time c d he, fun n g => ?_⟩
  apply (F.predict_bound c d E n g).trans
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (F.loss_game hE n)
    (by positivity)) le_rfl) le_rfl

end SSOWF.Prediction
