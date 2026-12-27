import SSOWF.Yao.Mask
import SSOWF.Yao.Mix

/-! Replace the public ciphertexts of every rule with a missing earlier premise
by independent uniform blocks. Each challenge changes only the stage at one vertex. -/

namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Turing.MultiTapeTM

variable {G : AccessFamily} (W : Network G)

def publicRow (n : ℕ) (b : Bool) (A : Word) (j : ℕ) (t random : Word)
    (p : ℕ → Word) (r : ℕ) : Word :=
  if W.erased n A j r then listRow n r random else W.openRow n b t p r

def present (n : ℕ) (A t : Word) (rows : ℕ → Word) : Word :=
  showTo n A (encList encBits ((List.range (W.count n)).map rows), (List.range n).map (key n t))

lemma present_congr {n : ℕ} {A : Finset (Fin n)} {s t : Word} {v w : ℕ → Word}
    (hv : ∀ r < W.count n, v r = w r)
    (hs : ∀ i ∈ A, key n s i.val = key n t i.val) :
    W.present n (coalitionBits A) s v = W.present n (coalitionBits A) t w := by
  apply (showTo_iff ..).mpr
  constructor
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.isLt,
      Option.map_some, Option.getD_some]
    exact hs i hi
  · exact congrArg (encList encBits) (List.map_congr_left fun _ h => hv _ (List.mem_range.mp h))

def pads (gen : Word → Word) (n : ℕ) (t : Word) (i : ℕ) := gen (key n t i)

def hybrid (gen : Word → Word) (n : ℕ) (b : Bool) (A : Word) (j : ℕ) (t random : Word) : Word :=
  W.present n A t (W.publicRow n b A j t random (pads gen n t))

/-- For a live vertex the challenge is unused. Otherwise the supplied string takes
the place of its entire generator output. -/
def trial (gen : Word → Word) (n : ℕ) (b : Bool) (A : Word) (j : ℕ)
    (z t random : Word) : Word :=
  if W.live n A j then W.hybrid gen n b A j t random else
    W.present n A t (W.publicRow n b A j t random (patch (pads gen n t) j z))

variable (gen : Word → Word) {n : ℕ} (b : Bool) (A : Finset (Fin n))

lemma initial (A t random : Word) :
    W.hybrid gen n b A 0 t random = showTo n A (W.share gen n b t) := by
  rfl

lemma last (h : ¬G n A) (t random : Word) :
    W.hybrid gen n b (coalitionBits A) (W.nodes n) t random =
      W.hybrid gen n false (coalitionBits A) (W.nodes n) t random := by
  apply W.present_congr _ (fun _ _ => rfl)
  intro r hr
  unfold publicRow
  by_cases he : W.target n r = W.nodes n
  · have hx : W.live n (coalitionBits A) (W.target n r) = false :=
      Bool.eq_false_iff.mpr (by rw [he]; exact fun e => h ((W.live_output n A).mp e))
    have hh := W.hidden_target A hr hx
    rw [he] at hh
    rw [ite_eq_left hh, ite_eq_left hh]
  · simp only [openRow, payload, ite_eq_right he]

lemma real_branch {j : ℕ} (hj : j < W.nodes n)
    (h : W.live n (coalitionBits A) j = false) {x : Word} (hx : x.length = n) (t random : Word) :
    W.trial gen n b (coalitionBits A) j (gen x) t random =
      W.hybrid gen n b (coalitionBits A) j (replaceRow n (W.nodes n) j x t) random := by
  rw [trial, ite_eq_right (Bool.eq_false_iff.mp h)]
  apply W.present_congr
  · intro r hr
    unfold publicRow
    split
    · rfl
    · next hne =>
      have hnot : W.target n r ≠ j := by
        rintro rfl
        exact hne (W.hidden_target A hr h)
      have he : W.payload n b t (W.target n r) =
          W.payload n b (replaceRow n (W.nodes n) j x t) (W.target n r) := by
        unfold payload
        split
        · rfl
        · next ht =>
          have hlt := lt_of_le_of_ne (W.target_bounds n r hr).2 ht
          rw [key, key, listRow_replaceRow hx t hlt, ite_eq_right hnot]
      unfold openRow
      rw [he]
      congr 2
      apply W.mask_congr
      intro i hi _
      simp only [patch, pads, key, listRow_replaceRow hx t hi, apply_ite gen]
  · intro i hi
    have hne : i.val ≠ j := by
      intro he
      have ht := (W.live_input n A i).mpr hi
      rw [he,h] at ht
      contradiction
    rw [key,key,listRow_replaceRow hx t (i.isLt.trans_le (W.nodes_ge n)),ite_eq_right hne]

lemma live_branch {j : ℕ} (h : W.live n (coalitionBits A) j = true) (z t random : Word) :
    W.trial gen n b (coalitionBits A) j z t random =
      W.hybrid gen n b (coalitionBits A) (j+1) t random := by
  rw [trial,ite_eq_left h]
  apply W.present_congr _ (fun _ _ => rfl)
  intro r _
  simp [publicRow,erased_step,h]

def freshRule (n : ℕ) (A : Word) (j r : ℕ) := !W.erased n A j r && W.uses n r j

lemma ideal_branch {j : ℕ} (hj : j < W.nodes n)
    (h : W.live n (coalitionBits A) j = false) (z t random : Word) :
    W.trial gen n b (coalitionBits A) j z t random =
      W.hybrid gen n b (coalitionBits A) (j+1) t
        (mix (W.count n) n (W.freshRule n (coalitionBits A) j)
          (W.openRow n b t (patch (pads gen n t) j [])) z random) := by
  rw [trial,ite_eq_right (Bool.eq_false_iff.mp h)]
  apply W.present_congr _ (fun _ _ => rfl)
  intro r hr
  unfold publicRow
  rw [W.erased_step, h, mix_row hr]
  cases he : W.erased n (coalitionBits A) j r
  · cases hu : W.uses n r j
    · simp only [freshRule, he, hu, Bool.false_or, Bool.false_and, Bool.false_eq_true,
        ite_false, openRow]
      congr 2
      apply W.mask_congr
      intro i _ hi
      exact ite_eq_right (by rintro rfl; rw [hu] at hi; contradiction)
    · simpa [freshRule,he,hu] using W.open_split hj hu b t (pads gen n t) z
  · simp [freshRule,he]

end SSOWF.Yao.Network
