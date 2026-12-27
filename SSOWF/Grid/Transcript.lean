import SSOWF.Grid.Lift
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder

/-! Move all shares after the first n into the public string. The two views are
interconvertible in polynomial time because the augmented coalition sees every
share in that suffix. -/

namespace SSOWF.Grid
open Turing.MultiTapeTM

def shrink (n : ℕ) (o : Transcript) : Transcript :=
  (encTranscript (o.1,o.2.drop n),o.2.take n)

def readout : Decoder encTranscript := Decoder.bits.pair Decoder.bits.list

def compact (n : ℕ) (z : Word) := encTranscript (shrink n (readout.decode z))

def expand (z : Word) :=
  let o := readout.decode z
  let tail := readout.decode o.1
  encTranscript (tail.1,o.2 ++ tail.2)

@[fun_prop] theorem shrink_time :
    ComputableInPolyTime (fun p : ℕ × Transcript => shrink p.1 p.2)
      (encProd encUnary encTranscript) encTranscript := by
  polytime [shrink,encTranscript]

@[fun_prop] theorem compact_time :
    ComputableInPolyTime (fun p : ℕ × Word => compact p.1 p.2) (encProd encUnary encBits) encBits :=
  (shrink_time.comp ((ComputableInPolyTime.fst encUnary encBits).prod
    (readout.computableInPolyTime.comp (ComputableInPolyTime.snd encUnary encBits)))).encoding_comp

@[fun_prop] theorem expand_time : ComputableInPolyTime expand encBits encBits := by
  have hd := readout.computableInPolyTime
  have ht := hd.comp hd.fst'
  exact (ht.fst'.prod (ComputableInPolyTime.listAppend' hd.snd' ht.snd')).encoding_comp

theorem expand_compact (n : ℕ) (o : Transcript) :
    expand (compact n (encTranscript o)) = encTranscript o := by
  simp only [expand,compact,readout.decode_enc,shrink,List.take_append_drop]

private def visible (m : ℕ) (x : Word) (ys : List Word) : List Word :=
  (List.range m).map fun i => if x.getD i false then ys.getD i [] else []

private theorem visible_drop {m n : ℕ} (x : Word) (ys : List Word) (hy : ys.length = m) :
    (visible m (augment m n x) ys).drop n = ys.drop n := by
  unfold visible
  apply List.ext_getElem (by simp [hy])
  intro i hi hi'
  have h : n+i < m := by simp only [List.length_drop,hy] at hi'; omega
  rw [List.getElem_drop,List.getElem_map,List.getElem_range,augment_getD _ _ _ h,
    ite_eq_right (not_lt.mpr (Nat.le_add_right n i)),ite_eq_left rfl,
    List.getD_eq_getElem ys _ (by omega),List.getElem_drop]

private theorem visible_take {m n : ℕ} (h : n ≤ m) (x : Word) (ys : List Word)
    (hy : ys.length = m) :
    (visible m (augment m n x) ys).take n = visible n x (ys.take n) := by
  unfold visible
  apply List.ext_getElem (by simp [Nat.min_eq_left h])
  intro i hi hi'
  have hn : i < n := by simpa using hi'
  rw [List.getElem_take,List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_range,
    augment_getD _ _ _ (hn.trans_le h),ite_eq_left hn,List.getD_eq_getElem ys _ (by omega),
    List.getD_eq_getElem (ys.take n) _ (by rw [List.length_take,hy,Nat.min_eq_left h]; exact hn),
    List.getElem_take]

theorem compact_show {m n : ℕ} (h : n ≤ m) (x : Word) (o : Transcript) (ho : o.2.length = m) :
    compact n (showTo m (augment m n x) o) = showTo n x (shrink n o) := by
  change compact n (encTranscript (o.1,visible m (augment m n x) o.2)) =
    encTranscript ((shrink n o).1,visible n x (shrink n o).2)
  simp only [compact,readout.decode_enc,shrink,visible_drop x o.2 ho,visible_take h x o.2 ho]

theorem expand_show {m n : ℕ} (h : n ≤ m) (x : Word) (o : Transcript) (ho : o.2.length = m) :
    expand (showTo n x (shrink n o)) = showTo m (augment m n x) o := by
  rw [← compact_show h x o ho,showTo,expand_compact]

end SSOWF.Grid
