import SSOWF.Grid

/-! With advice, fixed coalitions can be arbitrary functions of the security parameter.
A fixed-sequence guarantee covers independent randomized selection even when the
selection itself is unbounded, as long as the retained state is polynomial in length. -/

noncomputable section
namespace SSOWF.Grid
open Secrets Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter
open scoped Classical

namespace Dealer

variable (d : Dealer) {G : AccessFamily}

def fixedView (p : Param) (A : Finset (Fin p.2)) (b : Bool) : PMF Word :=
  (BitString.uniformList (d.coins p)).map fun r =>
    showTo p.2 (coalitionBits A) (d.share p b r)

def FixedPrivate (G : AccessFamily) : Prop :=
  ∀ N : ℕ → ℕ, PolynomiallyBounded N → ∀ A : ∀ k, Finset (Fin (N k)),
    (∀ᶠ k in atTop, ¬ G (N k) (A k)) →
      NonuniformlyIndistinguishable (fun k => d.fixedView (k,N k) (A k) false)
        (fun k => d.fixedView (k,N k) (A k) true)

lemma fixed_diagonal (h : d.FixedPrivate G) : d.diagonal.FixedPrivate G :=
  fun A ha => h id PolynomiallyBounded.id A ha

/-- The state may encode the coalition, its random tape and any additional
information chosen before the independent dealer tape is drawn. -/
def StaticPrivate (G : AccessFamily) : Prop :=
  ∀ N : ℕ → ℕ, PolynomiallyBounded N → ∀ T : ℕ → Type,
    ∀ [∀ k, Fintype (T k)] [∀ k, Nonempty (T k)],
    ∀ A : ∀ k, T k → Finset (Fin (N k)), (∀ᶠ k in atTop, ∀ t, ¬ G (N k) (A k t)) →
    ∀ state : ∀ k, T k → Word,
      (∃ l : ℕ → ℕ, PolynomiallyBounded l ∧ ∀ k t, (state k t).length ≤ l k) →
      let view := fun b k => (PMF.uniformOfFintype (T k)).bind fun t =>
        (d.fixedView (k,N k) (A k t) b).map (packBits (state k t))
      NonuniformlyIndistinguishable (view false) (view true)

theorem static_of_fixed (hp : d.FixedPrivate G) : d.StaticPrivate G := by
  intro N hN T inst ne A ha state hb
  obtain ⟨l,hl,hsize⟩ := hb
  intro view a hadv P hP
  let test := fun k (t : T k) y => P ((k,a k),packBits (state k t) y)
  let game := fun k b (t : T k) =>
    distinguishingGame (d.fixedView (k,N k) (A k t) b) (test k t)
  have best (k : ℕ) := Finset.exists_max_image Finset.univ
    (fun t => Game.advantage (game k false t) (game k true t)) Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_true_left] at best
  choose s hs using best
  let aux := fun k => (a k,state k (s k))
  have hlen : PolynomiallyBounded (fun k => (encProd encBits encBits (aux k)).length) := by
    simp only [aux,length_encProd,encBits_apply]
    exact (((PolynomiallyBounded.const 2).mul hadv).add (.const 1)).add
      (hl.mono_of_le fun k => hsize k (s k))
  let Q := fun v : (ℕ × (Word × Word)) × Word =>
    P ((v.1.1,v.1.2.1),packBits v.1.2.2 v.2)
  have hQ : IsPPTOn (encAdvisedInputWith (encProd encBits encBits)) encBool Q :=
    hP.preprocess (by realize_ppt [encAdvisedInput, encAdvisedInputWith, packBits])
  have h := hp N hN (fun k => A k (s k)) (ha.mono fun k hk => hk (s k)) _ hlen
  apply negligible_of_le (h.negligible_encoded (encAdvice := encProd encBits encBits)
    (advice := aux) hQ)
  intro k
  simp only [view,distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.bind_map,
    Function.comp_def]
  exact SSOWF.mixture (game k) (s k) (hs k)

theorem fixed_of_static (hp : d.StaticPrivate G) : d.FixedPrivate G := by
  intro N hN A ha a hadv
  have he := hp N hN (fun _ => Unit) (fun k _ => A k) (ha.mono fun _ h _ => h)
    (fun _ _ => []) ⟨_,PolynomiallyBounded.const 0,fun _ _ => le_rfl⟩ a hadv
  have h := he.map (f := fun _ z => dropDelimited z) (by polytime)
  have hc (b : Bool) (k : ℕ) :
      ((PMF.uniformOfFintype Unit).bind (fun _ =>
        (d.fixedView (k,N k) (A k) b).map (packBits []))).map dropDelimited =
      d.fixedView (k,N k) (A k) b := by
    rw [PMF.bind_const, PMF.map_comp]
    have hi : dropDelimited ∘ packBits [] = id := by
      funext w
      simp [packBits]
    rw [hi, PMF.map_id]
  simpa only [hc] using h

end Dealer
end SSOWF.Grid
