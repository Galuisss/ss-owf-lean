import SSOWF.Average
import CslibFrontier.Crypto.Computational.Basic
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval

/-! A prediction problem is given by a uniform evaluator on a fair tape.
The hidden bit is its first coordinate. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped Topology

abbrev Word := List Bool

lemma tape_add (m n : ℕ) (f : Word → ℝ) :
    avg (fun x : Bits (m+n) => f (List.ofFn x)) =
      avg (fun u : Bits m => avg fun v : Bits n => f (List.ofFn u ++ List.ofFn v)) := by
  rw [← avg_equiv (Fin.appendEquiv m n), avg_prod]
  exact avg_congr fun u => avg_congr fun v => congrArg f (List.ofFn_fin_append u v)

lemma tape_succ (n : ℕ) (f : Word → ℝ) :
    avg (fun x : Bits (n+1) => f (List.ofFn x)) =
      avg (fun b : Bool => avg fun v : Bits n => f (b :: List.ofFn v)) := by
  rw [← avg_equiv (Fin.consEquiv fun _ : Fin (n+1) => Bool), avg_prod]
  exact avg_congr fun b => avg_congr fun v => congrArg f (List.ofFn_cons b v)

lemma uniform_bind_avg {α : Type} [Fintype α] [Nonempty α] (f : α → PMF Bool) (b : Bool) :
    (((PMF.uniformOfFintype α).bind f) b).toReal = avg (fun x => (f x b).toReal) :=
  PMF.uniformOfFintype_bind_apply_toReal f b

lemma tape_bind_avg (n : ℕ) (f : Word → PMF Bool) (b : Bool) :
    (((BitString.uniformList n).bind f) b).toReal =
      avg (fun x : Bits n => (f (List.ofFn x) b).toReal) := by
  rw [BitString.uniformList, PMF.bind_map, uniform_bind_avg]
  rfl

lemma tape_map_avg (n : ℕ) (f : Word → Bool) (b : Bool) :
    (((BitString.uniformList n).map f) b).toReal =
      avg (fun x : Bits n => flag (f (List.ofFn x) = b)) := by
  rw [PMF.map, tape_bind_avg]
  apply avg_congr
  intro i
  simp [PMF.pure_apply, flag, apply_ite ENNReal.toReal, eq_comm]

lemma unary_bound {w : ℕ → ℕ} (h : ComputableInPolyTime w encUnary encUnary) :
    PolynomiallyBounded w := by
  apply PolyBounded.polynomiallyBounded
  change PolyBounded (fun n : ℕ => n) (fun n => w n)
  simpa only [encUnary_apply, List.length_replicate] using h.polyBounded_length

structure Prediction where
  width : ℕ → ℕ
  image : ℕ → Word → Word
  width_time : ComputableInPolyTime width encUnary encUnary
  image_time : ComputableInPolyTime (fun p : ℕ × Word => image p.1 p.2)
    (encProd encUnary encBits) encBits

namespace Prediction

variable (F : Prediction)

def error (n : ℕ) (g : Word → Bool) : ℝ :=
  avg fun x : Bits (F.width n) => flag (g (F.image n (List.ofFn x)) ≠ (List.ofFn x).headD false)

def pptError (n : ℕ) (D : Distinguisher) : ℝ :=
  avg fun x : Bits (F.width n) =>
    (ProbComp.eval (D n (F.image n (List.ofFn x))) (!(List.ofFn x).headD false)).toReal

def Easy : Prop := ∃ g : ℕ → Word → Bool, Tendsto (fun n => F.error n (g n)) atTop (𝓝 0)

def Hard : Prop :=
  ∀ D : Distinguisher, IsPPT encBool D → ∀ᶠ n in atTop, 1/4 ≤ F.pptError n D

end Prediction
end SSOWF
