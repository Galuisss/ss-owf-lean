import SSOWF.Yao.Dealer

/-! A ciphertext that uses one fixed premise is a translation of that premise's
pad block. A rule that omits a premise ignores its pad. -/

namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Finset

variable {G : AccessFamily} (W : Network G)

def patch (pads : ℕ → Word) (j : ℕ) (z : Word) : ℕ → Word :=
  fun i => if i = j then z else pads i

lemma mask_congr {n r : ℕ} {p q : ℕ → Word}
    (he : ∀ i < W.nodes n, W.uses n r i = true → p i = q i) :
    W.maskRow n r p = W.maskRow n r q := by
  unfold maskRow
  apply congrArg (listXor n)
  apply List.map_congr_left
  intro i hi
  split
  · next h => rw [he i (List.mem_range.mp hi) h]
  · rfl

lemma mask_split {n r j : ℕ} (hj : j < W.nodes n) (hu : W.uses n r j = true)
    (p : ℕ → Word) (z : Word) :
    W.maskRow n r (patch p j z) =
      listXor n [listRow n r z, W.maskRow n r (patch p j [])] := by
  let term (w : Word) (i : Fin (W.nodes n)) :=
    ofList n (if W.uses n r i.val then listRow n r (patch p j w i.val) else [])
  let t : Fin (W.nodes n) := ⟨j,hj⟩
  have e (w : Word) : W.maskRow n r (patch p j w) = List.ofFn (∑ i, term w i) := by
    rw [maskRow, List.map_range_eq_ofFn, listXor_eq_ofFn_sum]
  rw [e, e, listXor_pair, ofList_ofFn, List.ofFn_inj]
  rw [← add_sum_erase _ (term z) (mem_univ t), ← add_sum_erase _ (term []) (mem_univ t)]
  have hy : term z t = ofList n (listRow n r z) := by simp [term, t, hu, patch]
  have h0 : term [] t = 0 := by
    funext k
    simp [term, t, hu, patch, ofList, listRow, Bool.zero_eq_false]
  rw [hy, h0, zero_add]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro i hi
  have hn : i.val ≠ j := fun h => (mem_erase.mp hi).1 (Fin.ext h)
  simp [term,patch,hn]

def openRow (n : ℕ) (b : Bool) (tape : Word) (p : ℕ → Word) (r : ℕ) : Word :=
  listXor n [W.maskRow n r p, W.payload n b tape (W.target n r)]

lemma open_split {n r j : ℕ} (hj : j < W.nodes n) (hu : W.uses n r j = true)
    (b : Bool) (tape : Word) (p : ℕ → Word) (z : Word) :
    W.openRow n b tape (patch p j z) r =
      listXor n [listRow n r z, W.openRow n b tape (patch p j []) r] := by
  unfold openRow
  rw [W.mask_split hj hu]
  simp only [listXor_pair, ofList_ofFn, add_assoc]

def erased (n : ℕ) (A : Word) (j r : ℕ) : Bool :=
  (List.range j).any fun i => W.uses n r i && !W.live n A i

lemma erased_true {n : ℕ} {A : Word} {j r : ℕ} : W.erased n A j r = true ↔
    ∃ i < j, W.uses n r i = true ∧ W.live n A i = false := by
  simp [erased, List.any_eq_true]

lemma erased_step (n : ℕ) (A : Word) (j r : ℕ) :
    W.erased n A (j+1) r = (W.erased n A j r || (W.uses n r j && !W.live n A j)) := by
  simp [erased, List.range_succ]

lemma hidden_target {n : ℕ} (A : Finset (Fin n)) {r : ℕ} (hr : r < W.count n)
    (h : W.live n (coalitionBits A) (W.target n r) = false) :
    W.erased n (coalitionBits A) (W.target n r) r = true := by
  obtain ⟨hl,hu⟩ := W.target_bounds n r hr
  by_contra he
  apply Bool.eq_false_iff.mp h
  refine (W.live_aux n A _ hl hu).mpr ⟨r,hr,rfl,?_⟩
  intro i hi hi'
  by_contra hn
  exact he (W.erased_true.mpr ⟨i,W.uses_lt n r i hr hi hi',hi',Bool.eq_false_iff.mpr hn⟩)

end SSOWF.Yao.Network
