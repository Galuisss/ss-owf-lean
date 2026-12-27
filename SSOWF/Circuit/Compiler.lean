import SSOWF.Circuit.Invariants
import SSOWF.Circuit.Representation

/-! The same table produces a deterministic circuit and a sampler. The former drops
the tests and chains the monotone layers. The latter checks the tests directly on the
random tape and ignores the predecessor labels. -/

noncomputable section
namespace SSOWF.Separator
open Secrets MonotoneCircuit

def layer (M : ℕ) (T : Table) : Layer :=
  T.flatMap fun a => a.alts.map fun o => (a.wire,[pack M a.row o.sym],o.refs)

def compile (M rounds : ℕ) (T : Table) : Code := List.replicate rounds (layer M T)

variable {w D M n k i : ℕ} {T : Table} {t : Tape} {f : Source}
  {x : List Bool} {active : List ℕ}

theorem mem_layer :
    i ∈ step x active (layer M T) ↔
      ∃ a ∈ T, a.wire = i ∧ ∃ o ∈ a.alts,
        x.getD (pack M a.row o.sym) false = true ∧ ∀ j ∈ o.refs, j ∈ active := by
  rw [mem_step]
  constructor
  · rintro ⟨r,hr,hi,hx,hw⟩
    obtain ⟨a,ha,hr⟩ := List.mem_flatMap.mp hr
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hr
    exact ⟨a,ha,hi,o,ho,hx _ (List.mem_singleton_self _),hw⟩
  · rintro ⟨a,ha,hi,o,ho,hx,hw⟩
    refine ⟨_,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨o,ho,rfl⟩⟩,hi,?_,hw⟩
    simpa

private theorem run_succ (M r : ℕ) (T : Table) (x : List Bool) :
    (compile M (r+1) T).foldl (step x) [] =
      step x ((compile M r T).foldl (step x) []) (layer M T) := by
  simp only [compile,List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil]

namespace Valid

variable (V : Valid w D f T)
include V

theorem accept (t : Tape) (hx : ∀ j < w, x.getD (pack M j (f t j)) false = true) :
    eval (compile M D T) x = true := by
  suffices ∀ r i, D ≤ i+r → Live T t i → i ∈ (compile M r T).foldl (step x) [] by
    exact eval_true.mpr (this D 0 (by omega) (V.zero t))
  intro r
  induction r with
  | zero =>
    rintro i hr ⟨a,ha,rfl,_⟩
    have := (V.bounds a ha).2
    omega
  | succ r ih =>
    rintro i hr ⟨a,ha,rfl,ht⟩
    rw [run_succ,mem_layer]
    have hc := V.correct t a ha ht
    obtain ⟨o,ho,ht'⟩ := hc.select
    obtain ⟨he,hp⟩ := hc.hit o ho ht'
    refine ⟨a,ha,rfl,o,ho,by rw [he]; exact hx _ (V.bounds a ha).1,?_⟩
    intro j hj
    obtain ⟨hlt,hlive⟩ := hp j hj
    exact ih j (by omega) hlive

theorem reject (t : Tape) (hx : ∀ j < w, x.getD (pack M j (f t j)) false = false) :
    eval (compile M D T) x = false := by
  suffices ∀ r i, Live T t i → i ∉ (compile M r T).foldl (step x) [] by
    exact Bool.eq_false_iff.mpr fun h => this D 0 (V.zero t) (eval_true.mp h)
  intro r
  induction r with
  | zero => simp [compile]
  | succ r ih =>
    rintro i ⟨a,ha,rfl,ht⟩ h
    rw [run_succ,mem_layer] at h
    obtain ⟨b,hb,hba,o,ho,hx',hp⟩ := h
    obtain rfl := V.unique _ hb _ ha hba
    have ne : o.sym ≠ f t b.row := by
      intro e
      rw [e,hx _ (V.bounds b hb).1] at hx'
      contradiction
    obtain ⟨j,hj,hlive⟩ := (V.correct _ _ hb ht).miss _ ho ne
    exact ih j hlive (hp j hj)

end Valid

def matchTag (s : List Bool) (xs : Tag) : Bool :=
  xs.all fun p => s.getD (p.1 - 1) false == p.2

def selected (M : ℕ) (T : Table) (s : List Bool) (j : ℕ) : Bool :=
  T.any fun a => matchTag s a.tag &&
    (a.alts.any fun o => matchTag s o.tests && (pack M a.row o.sym == j))

def positive (n M : ℕ) (T : Table) (s : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i => selected M T s i.val

theorem matchTag_iff {s : Bits k} {xs : Tag} :
    matchTag (List.ofFn s) xs = true ↔ Holds (tapeOf s) xs := by
  simp only [matchTag,List.all_eq_true,beq_iff_eq,Holds,tapeOf]

theorem Valid.selected_iff (V : Valid w D f T) {s : Bits k} (j : ℕ) :
    selected M T (List.ofFn s) j = true ↔ ∃ r < w, pack M r (f (tapeOf s) r) = j := by
  simp only [selected,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,matchTag_iff]
  constructor
  · rintro ⟨a,ha,ht,o,ho,ht',rfl⟩
    have hs := ((V.correct _ _ ha ht).hit _ ho ht').1
    exact ⟨a.row,(V.bounds _ ha).1,by rw [hs]⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨a,ha,rfl,ht⟩ := V.cover (tapeOf s) _ hr
    have hc := V.correct _ _ ha ht
    obtain ⟨o,ho,ht'⟩ := hc.select
    exact ⟨a,ha,ht,o,ho,ht',by rw [(hc.hit _ ho ht').1]⟩

variable {W : Words}

namespace Representation

variable (R : Representation W w M f) (hn : w*M ≤ n)

def place (hn : w*M ≤ n) : W.Party ↪ Fin n where
  toFun p := ⟨pack M (R.row p.1) (R.sym p.1 p.2),
    (pack_lt (R.row_lt _) (R.sym_lt _ _)).trans_le hn⟩
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    obtain ⟨hi,hs⟩ := (pack_eq (R.sym_lt i x) (R.sym_lt j y)).mp (congrArg Fin.val h)
    obtain rfl := R.row_inj hi
    exact Prod.ext rfl (R.sym_inj _ hs)

theorem word_eq (V : Valid w D f T) (s : Bits k) (hn : w*M ≤ n) :
    positive n M T (List.ofFn s) = (W.word (R.seed (tapeOf s))).map (R.place hn) := by
  classical
  ext p
  simp only [positive,Finset.mem_filter,Finset.mem_univ,true_and,V.selected_iff,
    Finset.mem_map,Words.word,Finset.mem_image]
  constructor
  · rintro ⟨r,hr,he⟩
    obtain ⟨i,rfl⟩ := R.row_onto _ hr
    rw [R.get] at he
    exact ⟨_,⟨i,rfl⟩,Fin.ext he⟩
  · rintro ⟨_,⟨i,rfl⟩,rfl⟩
    exact ⟨_,R.row_lt i,by rw [R.get]; rfl⟩

include R

theorem source_member (V : Valid w D f T) (s : Bits k) (hn : w*M ≤ n)
    (r : ℕ) (hr : r < w) :
    ∃ i ∈ positive n M T (List.ofFn s), i.val = pack M r (f (tapeOf s) r) := by
  classical
  obtain ⟨j,rfl⟩ := R.row_onto r hr
  rw [R.word_eq V s hn,R.get]
  exact ⟨_,Finset.mem_map.mpr ⟨_,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩,rfl⟩

theorem separates (V : Valid w D f T) (s : Bits k) (hn : w*M ≤ n) :
    let A := positive n M T (List.ofFn s)
    eval (compile M D T) (coalitionBits A) = true ∧
    eval (compile M D T) (coalitionBits Aᶜ) = false := by
  constructor
  · exact V.accept (tapeOf s) (fun j hj => (coalitionBits_read ..).mpr (R.source_member V s hn j hj))
  · apply V.reject (tapeOf s)
    intro j hj
    obtain ⟨i,hi,e⟩ := R.source_member V s hn j hj
    rw [← e]
    exact Bool.eq_false_iff.mpr fun h => (Finset.mem_compl.mp ((coalitionBits_fin _ i).mp h)) hi

end Representation
end SSOWF.Separator
