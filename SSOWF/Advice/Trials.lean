import SSOWF.Advice.Prediction

/-! Advice for the reduction from a planted coordinate in a direct product.
The evaluator sees parameter N−1 throughout a run at N. The inlined program below
is definitionally CSLib Frontier's amplificationTrialInverter. -/

noncomputable section
namespace SSOWF.Advice
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM OneWayAmplification

def blocks (q : ℕ → ℕ) (n : ℕ) := 2 * q (n+1) * (n+1)
def productLen (q : ℕ → ℕ) (n : ℕ) := blocks q n * (n+1)
def productCore (q : ℕ → ℕ) (f : Word → Word) :=
  parallelCore (blocks q) (fun n => n+1) f

private def run (q p L : ℕ → ℕ) (f : Word → Word) (c d : ℕ) (M : Machine)
    (v : (ℕ × Word) × Word) : ProbComp Word :=
  let n := v.1.1 - 1
  let k := blocks q n
  let size := productLen q n
  let trials := 4 * q (n+1) * (k * p n)
  let seedSize := size + c * (2*n + k * L (n+1) + 2)^d
  let one (seed : Word) := pickPreimage f v.2 ((List.range k).map fun j =>
    let image := plantedImage (blocks q) (fun i => i+1) f n j v.2 (seed.take size)
    BitString.listRow (n+1) j (M ((n,v.1.2),image) (seed.drop size)))
  (fun coins => pickPreimage f v.2 ((List.range trials).map fun i =>
    one (BitString.listRow seedSize i coins))) <$> BitString.sampleList (trials * seedSize)

lemma trials {f : Word → Word} {q p L : ℕ → ℕ}
    (hf : ComputableInPolyTime f encBits encBits)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hl : ComputableInPolyTime L encUnary encUnary)
    {a : ℕ → Word} (ha : PolynomiallyBounded (fun n => (a n).length))
    {M : Machine} (hM : Fast M) (c d : ℕ) :
    Advised encBits (amplificationTrialInverter q p L f c d (plug M a)) := by
  refine ⟨fun N => a (N-1), run q p L f c d M, ha.comp ?_, ?_, fun _ _ => rfl⟩
  · exact PolynomiallyBounded.id.mono_of_le (fun n => Nat.sub_le _ _)
  · unfold Fast encAdvisedInput encAdvisedInputWith at hM
    realize_ppt [run, pickPreimage, productLen, blocks, plantedImage, encAdvisedInput,
      encAdvisedInputWith]

end SSOWF.Advice
