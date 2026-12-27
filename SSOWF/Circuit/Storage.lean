import SSOWF.Circuit.Witness
import SSOWF.Circuit.Size

/-! The intermediate states of the iterative generator use only polynomially many bits,
including delimiters and unary wire labels. -/

noncomputable section
namespace SSOWF.Separator
open Secrets Turing.MultiTapeTM

abbrev encTag : Tag ↪ List Bool := encList (encProd encUnary encBool)

abbrev encAlt : Alt ↪ List Bool := encProd encUnary (encProd encTag (encList encUnary))

abbrev encEntry : Entry ↪ List Bool :=
  encProd (encProd encUnary encUnary) (encProd encTag (encList encAlt))

abbrev encTable : Table ↪ List Bool := encList encEntry

abbrev encStage : Stage ↪ List Bool :=
  encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encTable

namespace Storage

def prod (a b : ℕ) := 2*a + 1 + b
def list (n b : ℕ) := n * (2*b + 1)

def tag (B : ℕ) := list B (prod B 1)
def alt (B : ℕ) := prod B (prod (tag B) (list B B))
def entry (B : ℕ) := prod (prod B B) (prod (tag B) (list B (alt B)))
def capacity (B : ℕ) := prod (prod (prod B B) (prod B B)) (list B (entry B))

variable {B a b w D M : ℕ}

private theorem prod_le {α β : Type} {ea : α ↪ List Bool} {eb : β ↪ List Bool} {p : α × β}
    (ha : (ea p.1).length ≤ a) (hb : (eb p.2).length ≤ b) :
    (encProd ea eb p).length ≤ prod a b := by rw [length_encProd,prod]; omega

private theorem list_le {α : Type} {e : α ↪ List Bool} {xs : List α}
    (h : xs.length ≤ B) (hb : ∀ x ∈ xs, (e x).length ≤ b) :
    (encList e xs).length ≤ list B b :=
  (length_encList_le e xs hb).trans (Nat.mul_le_mul_right _ h)

private theorem counter_le {n : ℕ} (h : n ≤ B) : (encUnary n).length ≤ B := by
  simpa only [encUnary_apply,List.length_replicate] using h

private theorem tag_le {xs : Tag} (hw : w ≤ B) (h : TagBound w xs) :
    (encTag xs).length ≤ tag B :=
  list_le (h.1.le.trans hw) (fun p hp => prod_le (counter_le ((h.2 p hp).le.trans hw)) (by simp))

private theorem alt_le {o : Alt} (hw : w ≤ B) (hD : D ≤ B) (hM : M ≤ B)
    (h : AltBound w D M o) : (encAlt o).length ≤ alt B :=
  prod_le (counter_le (h.1.le.trans hM)) (prod_le (tag_le hw h.2.1)
    (list_le (h.2.2.1.le.trans hw) (fun _ hi => counter_le ((h.2.2.2 _ hi).le.trans hD))))

private theorem entry_le {e : Entry} (hw : w ≤ B) (hD : D ≤ B) (hM : M ≤ B)
    (hM' : M*M ≤ B) (he : e.row < w ∧ e.wire < D)
    (h : EntryBound w D M e) : (encEntry e).length ≤ entry B :=
  prod_le (prod_le (counter_le (he.2.le.trans hD)) (counter_le (he.1.le.trans hw)))
    (prod_le (tag_le hw h.1)
      (list_le (h.2.1.trans hM') (fun _ ho => alt_le hw hD hM (h.2.2 _ ho))))

private theorem stage_le {a k n : ℕ} (hw : width a k ≤ n) (hM : 2^letters a k ≤ n) :
    (encStage (stage a k)).length ≤ capacity (n*n) := by
  have V := validTable a k
  have H := compactTable a k
  have hn : 0 < n := (width_pos _ _).trans_le hw
  have hn' := Nat.le_mul_of_pos_right n hn
  have hw' := hw.trans hn'
  have hD := H.wires.trans (Nat.mul_le_mul hw hw)
  have hM' := hM.trans hn'
  have hl : letters a k ≤ n*n := Nat.lt_two_pow_self.le.trans hM'
  refine prod_le (prod_le (prod_le (counter_le hw') (counter_le hD))
    (prod_le (counter_le hl) (counter_le hM'))) ?_
  exact list_le (H.entries.le.trans hD) fun e he =>
    entry_le hw' hD hM' (Nat.mul_le_mul hM hM) (V.bounds e he) (H.bound e he)

theorem width_mono (a : ℕ) {j k : ℕ} (h : j ≤ k) : width a j ≤ width a k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [width,sq]
    exact ih.trans (le_spanSize (width a k) (letters a k+2))

theorem intermediate {n j : ℕ} (hj : j ≤ paramK n) :
    (encStage (stage (paramA n) j)).length ≤ capacity ((n+1)*(n+1)) := by
  have h := param_fits n
  apply stage_le
  · exact (width_mono _ hj).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans h)
  · have hl : letters (paramA n) j ≤ letters (paramA n) (paramK n) := by unfold letters; omega
    exact (Nat.pow_le_pow_right (by decide) hl).trans
      ((Nat.le_mul_of_pos_left _ (width_pos _ _)).trans h)

theorem polynomial :
    PolyBounded (fun n => (encUnary n).length) (fun n => capacity ((n+1)*(n+1))) := by
  apply ComputableInPolyTime.polyBounded
  unfold capacity entry alt tag list prod
  polytime

end Storage
end SSOWF.Separator
