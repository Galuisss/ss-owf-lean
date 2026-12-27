import SSOWF.View

/-! Reindex the hard instance by a polynomially related length. A fixed auxiliary
coalition may be opened in both games and charged to the public observation. -/

noncomputable section
namespace SSOWF
open Secrets Cslib Cslib.Crypto Filter Real
open scoped Topology Classical

structure Padded (G : AccessFamily) where
  size : ℕ → ℕ
  grows : Tendsto size atTop atTop
  lower : ∃ c : ℕ, ∀ᶠ n in atTop, n ≤ (size n)^c
  level : ℕ → ℕ := fun n => kOf (size n)
  deep : Tendsto level atTop atTop
  capped : ∀ᶠ n in atTop, level n ≤ kOf (size n)
  sampler : Sampler
  common : ∀ n : ℕ, Finset (Fin n)
  pos : ∀ n : ℕ, Bits (sampler.size n) → Finset (Fin n)
  neg : ∀ n : ℕ, Bits (sampler.size n) → Finset (Fin n)
  run : ∀ᶠ n in atTop, ∀ t, sampler.run n (List.ofFn t) = coalitionBits (neg n t ∪ common n)
  accepts : ∀ᶠ n in atTop, ∀ t, G n (pos n t ∪ common n)
  rejects : ∀ᶠ n in atTop, ∀ t, ¬G n (neg n t ∪ common n)
  samples : ∀ᶠ n in atTop, Samples (family (aOf (size n)) (level n)) (pos n) (neg n)

end SSOWF
