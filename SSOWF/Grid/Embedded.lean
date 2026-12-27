import SSOWF.Grid.Fixed

/-! Transport arbitrary fixed coalitions to the paired length. Values outside the
chosen sequence are filled by the empty set, which the extra selector makes legal. -/

noncomputable section
namespace SSOWF.Grid
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

variable {G : AccessFamily} (L : Lift G)

lemma align (N : ℕ → ℕ) (A : ∀ k, Finset (Fin (N k))) :
    ∃ B : ∀ m, Finset (Fin m), (∀ m, ¬ L.H m (B m)) ∧
      ∀ k, ¬G (N k) (A k) → coalitionBits (B (index (k,N k))) =
        augment (index (k,N k)) (N k) (coalitionBits (A k)) := by
  classical
  have h (m : ℕ) : ∃ B : Finset (Fin m), ¬L.H m B ∧
      ∀ k, index (k,N k) = m → ¬G (N k) (A k) →
        coalitionBits B = augment m (N k) (coalitionBits (A k)) := by
    by_cases he : ∃ k, index (k,N k) = m ∧ ¬G (N k) (A k)
    · obtain ⟨k,rfl,hk⟩ := he
      obtain ⟨B,hB,hg⟩ := L.indexed (k,N k) (A k)
      refine ⟨B,fun h => hk (hg.mp h),?_⟩
      intro l hel _
      have e : l = k := by
        simpa only [decode_index] using congrArg (fun m => (decode m).1) hel
      subst l
      exact hB
    · exact ⟨∅,L.empty m,fun k e h => (he ⟨k,e,h⟩).elim⟩
  choose B hB hA using h
  exact ⟨B,hB,fun k hk => hA _ k rfl hk⟩

theorem deploy_fixed (d : SSOWF.Dealer) (h : d.FixedPrivate L.H) :
    (deploy d).FixedPrivate G := by
  intro N _ A ha a hadv P hP
  obtain ⟨B,hB,hA⟩ := align L N A
  let advice (m : ℕ) := a (decode m).1
  let Q := fun q : (ℕ × Word) × Word =>
    P (((decode q.1.1).1,q.1.2), compact (count q.1.1) q.2)
  have ht : IsPPTOn encAdvisedInput encBool Q :=
    hP.preprocess (by realize_ppt [encAdvisedInput,encAdvisedInputWith])
  have hh := h B (Eventually.of_forall hB) advice
    (hadv.comp (unary_bound decode_time.fst')) Q ht
  apply negligible_of_eventually_le (negligible_index hh N)
  filter_upwards [ha] with k hk
  let p := (k,N k)
  have he (b : Bool) :
      (d.fixedView (B (index p)) b).map (compact (N k)) = (deploy d).fixedView p (A k) b := by
    rw [SSOWF.Dealer.fixedView,Dealer.fixedView,PMF.map_comp]
    apply PMF.map_congr_on_support
    intro r hr
    have ho := d.length (index p) b r (BitString.length_of_mem_support_uniformList hr)
    simp only [Function.comp_apply, p, hA k hk, deploy]
    exact compact_show (lt_index (k,N k)).le _ _ ho
  have hh' (b : Bool) :
      distinguishingGame ((deploy d).fixedView p (A k) b) (fun y => P ((k,a k),y)) =
      distinguishingGame (d.fixedView (B (index p)) b)
        (fun y => Q ((index p,advice (index p)),y)) := by
    rw [← he b]
    simp only [distinguishingGame_eq_bind,PMF.monad_bind_eq_bind,PMF.bind_map,
      Function.comp_def, Q, advice, decode_index, count_index]
    rfl
  exact le_of_eq (congrArg₂ Game.advantage (hh' false) (hh' true))

end SSOWF.Grid
