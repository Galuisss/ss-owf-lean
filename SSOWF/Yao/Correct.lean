import SSOWF.Yao.Reconstruction
import SSOWF.Yao.Mask
import CslibFrontier.Computability.Probabilistic.PPT.Extension

/-! Perfect reconstruction on every honest tape at every positive length. The typed
decoder extends to a strict PPT program on the actual coalition and view encoding. -/

namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

variable {G : AccessFamily} (W : Network G) (gen : Word → Word) {n : ℕ}

def honest (n : ℕ) (A : Finset (Fin n)) (b : Bool) (t : Word) : Readout :=
  (n,coalitionBits A,(List.range (W.count n)).map (W.cipher gen n b t),
    (List.range n).map fun i =>
      if (coalitionBits A).getD i false then ((List.range n).map (key n t)).getD i [] else [])

private theorem get_range {k i : ℕ} (h : i < k) (f : ℕ → Word) :
    ((List.range k).map f).getD i [] = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using h),List.getElem_map,List.getElem_range]

theorem recoverOne_honest (A : Finset (Fin n)) (b : Bool) (t : Word) (acc : List Word)
    (hN : acc.length ≤ W.nodes n)
    (ha : ∀ j < acc.length, W.live n (coalitionBits A) j = true →
      acc.getD j [] = W.payload n b t j)
    (hi : W.live n (coalitionBits A) acc.length = true) :
    W.recoverOne gen (W.honest gen n A b t) acc = W.payload n b t acc.length := by
  unfold honest recoverOne
  dsimp only
  by_cases h : acc.length < n
  · rw [ite_eq_left h]
    have he := (coalitionBits_fin A ⟨acc.length,h⟩).mpr
      ((W.live_input n A ⟨acc.length,h⟩).mp hi)
    change (coalitionBits A).getD acc.length false = true at he
    rw [get_range h,ite_eq_left he,get_range h,payload,ite_eq_right (h.trans_le (W.nodes_ge n)).ne]
    exact List.take_of_length_le (length_listRow ..).le
  · rw [ite_eq_right h]
    let r := W.choose n (coalitionBits A) acc.length
    obtain ⟨hr,ht,hj⟩ := W.choose_spec A (le_of_not_gt h) hN hi
    have hm : W.maskRow n r (fun j => gen (acc.getD j [])) =
        W.maskRow n r (fun j => gen (key n t j)) := by
      apply W.mask_congr
      intro j hj' hu
      have hlt := W.uses_lt n r j hr hj' hu
      have hja : j < acc.length := hlt.trans_eq ht
      rw [ha j hja (hj j hj' hu),payload,ite_eq_right hj'.ne]
    rw [get_range hr,hm,cipher,ht]
    apply listXor_pair_self_left_of_length
    unfold payload key
    split <;> simp

private theorem prefix_get {xs : List Word} {i : ℕ} (hi : i < xs.length) (a : Word) :
    (xs ++ [a]).getD i [] = xs.getD i [] := by
  rw [List.getD_eq_getElem _ _ (by simp; omega),List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

theorem recovered (A : Finset (Fin n)) (b : Bool) (t : Word) (m : ℕ)
    (hm : m ≤ W.nodes n + 1) :
    let acc := (W.push gen (W.honest gen n A b t))^[m] []
    acc.length = m ∧ ∀ j < m, W.live n (coalitionBits A) j = true →
      acc.getD j [] = W.payload n b t j := by
  induction m with
  | zero => simp
  | succ m ih =>
    let p := W.honest gen n A b t
    let acc := (W.push gen p)^[m] []
    obtain ⟨hl,ha⟩ := ih (by omega)
    change acc.length = m at hl
    rw [Function.iterate_succ_apply']
    change (acc ++ [W.recoverOne gen p acc]).length = m + 1 ∧
      ∀ j < m + 1, W.live n (coalitionBits A) j = true →
        (acc ++ [W.recoverOne gen p acc]).getD j [] = W.payload n b t j
    refine ⟨by simp [hl],?_⟩
    intro j hj hv
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with e|hj'
    · subst j
      rw [List.getD_append_right _ _ _ _ hl.le,hl,Nat.sub_self]
      change W.recoverOne gen p acc = W.payload n b t m
      rw [← hl] at hv ⊢
      exact W.recoverOne_honest gen A b t acc (by omega)
        (fun i hi => ha i (hi.trans_eq hl)) hv
    · rw [prefix_get (hj'.trans_eq hl.symm)]
      exact ha j hj' hv

theorem recover_honest (hn : 0 < n) (A : Finset (Fin n)) (hA : G n A) (b : Bool) (t : Word) :
    W.recover gen (W.honest gen n A b t) = b := by
  have h := (W.recovered gen A b t (W.nodes n + 1) le_rfl).2 (W.nodes n)
    (Nat.lt_succ_self _) ((W.live_output n A).mpr hA)
  change (((W.push gen (W.honest gen n A b t))^[W.nodes n+1] []).getD (W.nodes n) []).getD 0 false = b
  rw [h,payload,ite_eq_left rfl]
  simp [hn]

def layout (p : Readout) : ℕ × Word :=
  (p.1,packBits p.2.1 (encTranscript (encList encBits p.2.2.1,p.2.2.2)))

theorem correct (hg : ComputableInPolyTime gen encBits encBits) : (W.dealer gen hg).Correct G := by
  obtain ⟨R,hR,he⟩ := (W.recover_time gen hg).isPPTOn.exists_bool_factor
    (words := encProd encUnary encBits) (toWords := layout) (fun _ => rfl)
  refine ⟨fun n y => R (n,y),hR,fun _ => 0,negligible_zero,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  intro A hA b
  apply avg_le
  intro t
  change (ProbComp.eval (R (layout (W.honest gen n A b (List.ofFn t)))) (!b)).toReal ≤ _
  rw [← he,W.recover_honest gen hn A hA,ProbComp.eval_pure,PMF.pure_apply,ite_eq_right (Bool.not_ne_self b)]
  simp

end SSOWF.Yao.Network
