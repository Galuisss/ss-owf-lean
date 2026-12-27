import SSOWF.Advice.Basic

/-! Schedule reindexing with polynomial advice. For each inner parameter choose the
outer length with the best success among the bounded set of candidates. -/

noncomputable section
namespace SSOWF.Advice
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter OneWayReindex
open scoped NNReal Classical

variable {m : ℕ → ℕ} (core : ℕ → Word → Word)

def atLength (I : Inverter) (M : ℕ) : Inverter := fun n y => I M (wrappedImage n y)

lemma pointwise (I : Inverter) {M : ℕ} (hM : m 0 ≤ M) :
    Game.succProbability (ProbComp.eval (inversionGame (reindex m core) I M)) ≤
      familySucc m core (atLength I M) (GeneratorReindex.parameter m M) := by
  let n := GeneratorReindex.parameter m M
  have hmn : m n ≤ M := GeneratorReindex.parameter_fits hM
  have he : ProbComp.eval (inversionGame (reindex m core) I M) =
      (BitString.uniformList (m n)).bind (fun x =>
        (ProbComp.eval (atLength I M n (core n x))).map fun w =>
          reindex m core w == wrappedImage n (core n x)) := by
    rw [← BitString.uniformList_take hmn, PMF.bind_map]
    simp only [inversionGame, inversionExperiment, ProbComp.eval_bind, BitString.eval_sampleList,
      ProbComp.eval_pure, PMF.map]
    apply PMF.bind_congr_on_support
    intro x hx
    simp only [Function.comp_apply, atLength, reindex,
      BitString.length_of_mem_support_uniformList hx, n]
    rfl
  rw [he]
  unfold familySucc familyInversionGame
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList, PMF.map]
  apply Game.succProbability_bind_mono_on_support
  intro x _
  apply Game.succProbability_bind_mono_on_support
  intro w _
  change Game.succProbability (PMF.pure (reindex m core w == wrappedImage n (core n x))) ≤
    Game.succProbability (PMF.pure (core n (w.take (m n)) == core n x))
  by_cases h : reindex m core w = wrappedImage n (core n x)
  · have h' := wrappedImage_inj.mp h
    have hw : core n (w.take (m n)) = core n x := by
      have he' := h'.2
      rw [h'.1] at he'
      exact he'
    simp [h,hw]
  · simp [h, Game.succProbability]

lemma best_lengths (m : ℕ → ℕ) (I : Inverter) :
    ∃ M : ℕ → ℕ, (∀ n, M n ≤ m (n+1)) ∧ ∀ n r, r ≤ m (n+1) →
      familySucc m core (atLength I r) n ≤ familySucc m core (atLength I (M n)) n := by
  have h (n : ℕ) := Finset.exists_max_image (Finset.range (m (n+1)+1))
    (fun r => familySucc m core (atLength I r) n) (by simp)
  simp only [Finset.mem_range, Nat.lt_succ_iff] at h
  choose M hM hopt using h
  exact ⟨M,hM,hopt⟩

lemma advised_lengths {I : Inverter} (h : Advised encBits I)
    {M : ℕ → ℕ} (hm : PolynomiallyBounded M) :
    Advised encBits (fun n => atLength I (M n) n) := by
  obtain ⟨a,P,ha,hp,hI⟩ := h
  have hh : PolynomiallyBounded (fun n =>
      (encProd encUnary encBits (M n,a (M n))).length) := by
    simp only [length_encProd,encUnary_apply,List.length_replicate,encBits_apply]
    exact ((((PolynomiallyBounded.const 2).mul hm).add (.const 1)).add (ha.comp hm))
  let Q := fun q : (ℕ × (ℕ × Word)) × Word => P (q.1.2, wrappedImage q.1.1 q.2)
  have ht : IsPPTOn (encAdvisedInputWith (encProd encUnary encBits)) encBits Q := by
    unfold Q
    exact hp.preprocess (by realize_ppt [encAdvisedInput, encAdvisedInputWith, wrappedImage])
  have heq : (fun n => atLength I (M n) n) = (fun n y => Q ((n,M n,a (M n)),y)) :=
    funext fun n => funext fun y => hI _ _
  rw [heq]
  exact advised_typed _ (fun n => (M n, a (M n))) hh Q ht

lemma lift (hm : ComputableInPolyTime m encUnary encUnary) (hge : ∀ n, n+1 ≤ m n)
    {I : Inverter} (hI : Advised encBits I) :
    ∃ J : Inverter, Advised encBits J ∧ ∀ᶠ r in atTop,
      Game.succProbability (ProbComp.eval (inversionGame (reindex m core) I r)) ≤
        familySucc m core J (GeneratorReindex.parameter m r) := by
  obtain ⟨M,hM,hmax⟩ := best_lengths core m I
  have hb : PolynomiallyBounded M :=
    ((unary_bound hm).comp (PolynomiallyBounded.id.add (.const 1))).mono_of_le hM
  refine ⟨fun n => atLength I (M n) n, advised_lengths hI hb, ?_⟩
  filter_upwards [eventually_ge_atTop (m 0)] with r hr
  apply (pointwise core I hr).trans
  have hlt := GeneratorReindex.lt_length_succ_parameter hge r
  let n := GeneratorReindex.parameter m r
  exact (hmax n r hlt.le).trans_eq (by rfl)

lemma reindex_weak (hm : ComputableInPolyTime m encUnary encUnary)
    (hge : ∀ n, n+1 ≤ m n) {q : Polynomial ℕ} (hq : ∀ n, 0 < q.eval n)
    (h : ∀ I, Advised encBits I → ∀ᶠ n in atTop,
      (familySucc m core I n : ℝ) ≤ 1 - 1 / ((q.eval n : ℕ) : ℝ)) :
    weakAt (reindex m core) (fun n => q.eval n) := by
  intro I hI
  obtain ⟨J,hJ,hr⟩ := lift core hm hge hI
  filter_upwards [hr, (GeneratorReindex.parameter_tendsto m).eventually (h J hJ)] with r h₁ h₂
  refine (le_trans (by exact_mod_cast h₁ :
    (Game.succProbability (ProbComp.eval (inversionGame (reindex m core) I r)) : ℝ) ≤
      (familySucc m core J (GeneratorReindex.parameter m r) : ℝ)) h₂).trans ?_
  exact sub_le_sub le_rfl (one_div_le_one_div_of_le (Nat.cast_pos.mpr (hq _))
    (Nat.cast_le.mpr (Polynomial.eval_mono q (GeneratorReindex.parameter_le m r))))

lemma reindex_strong (hm : ComputableInPolyTime m encUnary encUnary)
    (hge : ∀ n, n+1 ≤ m n)
    (hf : ComputableInPolyTime (fun q : ℕ × Word => core q.1 q.2)
      (encProd encUnary encBits) encBits)
    (h : ∀ I, Advised encBits I → Negligible (familySucc m core I)) :
    NonuniformOneWay (reindex m core) := by
  refine NonuniformOneWay.of_inversion_negligible (computableInPolyTime_reindex hm hf) ?_
  intro P hp a ha
  obtain ⟨J,hJ,hr⟩ := lift core hm hge (I := fun n y => P ((n,a n),y))
    ⟨a,P,ha,hp,fun _ _ => rfl⟩
  apply negligible_of_eventually_le _ hr
  exact (h J hJ).comp_of_polynomial_bound (GeneratorReindex.parameter_tendsto m)
    ((unary_bound hm).comp (PolynomiallyBounded.id.add (.const 1)))
    (Eventually.of_forall fun r => (GeneratorReindex.lt_length_succ_parameter hge r).le)

end SSOWF.Advice
