import SSOWF.Circuit.Compiler
import SSOWF.Circuit.Model
import SSOWF.Parameters

/-! The all-length witness. Its generator uses the parameters of `Words.Parameters`.
When the estimates fail it returns the first input bit, with zero on an empty input.
Padding is ignored by the circuit and included by the negative sampler. -/

noncomputable section
namespace SSOWF
open Secrets Filter MonotoneCircuit

namespace Separator

/-- The four numerical fields are the row count, wire count, mask length and alphabet size. -/
abbrev Stage := ((ℕ × ℕ) × ℕ × ℕ) × Table
abbrev Stage.rows (S : Stage) := S.1.1.1
abbrev Stage.wires (S : Stage) := S.1.1.2
abbrev Stage.bits (S : Stage) := S.1.2.1
abbrev Stage.alph (S : Stage) := S.1.2.2
abbrev Stage.entries (S : Stage) := S.2

def stage (a k : ℕ) : Stage :=
  (((width a k,wireCount a k), letters a k, 2^letters a k),table a k)

def ready (n : ℕ) : Bool :=
  let L := Nat.log 2 n
  decide (0 < n ∧ 2*scale L + 2*depth L + cost L ≤ L ∧ 3*cost L + 1 ≤ scale L)

theorem ready_eventually : ∀ᶠ n : ℕ in atTop, ready n = true := by
  filter_upwards [eventually_gt_atTop 0,
    (log_grows.comp (log_grows.comp log_grows)).eventually (eventually_ge_atTop (16*12+8))]
    with n hn hg
  obtain ⟨h,hm,_⟩ := estimates 12 (Nat.log 2 n) (by decide) hg
  exact decide_eq_true ⟨hn,h,hm⟩

theorem fits {n : ℕ} (hn : ready n = true) :
    width (aOf n) (kOf n) * 2^letters (aOf n) (kOf n) ≤ n := by
  unfold ready at hn
  obtain ⟨h,h₁,h₂⟩ := of_decide_eq_true hn
  have hs := (size_and_margin (Nat.log 2 n) h₁ h₂).1
  rw [Words.party_count] at hs
  exact hs.trans (Nat.pow_log_le_self 2 (Nat.ne_of_gt h))

def paramA (n : ℕ) := if ready n then aOf n else 0
def paramK (n : ℕ) := if ready n then kOf n else 0

theorem param_fits (n : ℕ) :
    width (paramA n) (paramK n) * 2^letters (paramA n) (paramK n) ≤ n+1 := by
  by_cases hn : ready n = true
  · simpa only [paramA,paramK,ite_eq_left hn] using Nat.le_succ_of_le (fits hn)
  · simp [paramA,paramK,hn,width,letters]

def load (n : ℕ) := stage (paramA n) (paramK n)

theorem load_eq {n : ℕ} (hn : ready n = true) : load n = stage (aOf n) (kOf n) := by
  simp [load,paramA,paramK,hn]

def generate (n : ℕ) : Code :=
  if ready n then compile (load n).alph (load n).wires (load n).entries
  else [[(0,[0],[])]]

def coalition (n : ℕ) (s : List Bool) : Finset (Fin n) :=
  if ready n then positive n (load n).alph (load n).entries s else Finset.univ

def pick (n : ℕ) (s : List Bool) (i : ℕ) : Bool :=
  if ready n then selected (load n).alph (load n).entries s i else true

def draw (negative : Bool) (p : ℕ × List Bool) : List Bool :=
  (List.range p.1).map fun i => negative ^^ pick p.1 p.2 i

theorem draw_bits (negative : Bool) (n : ℕ) (s : List Bool) :
    draw negative (n,s) = coalitionBits (if negative then (coalition n s)ᶜ else coalition n s) := by
  unfold draw coalitionBits
  apply List.ext_getElem (by simp)
  intro i h h'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  cases negative <;> by_cases hn : ready n = true <;> simp [pick,coalition,hn,positive]

end Separator

open Separator

def seedLen (n : ℕ) := if ready n then (load n).rows - 1 else 0

theorem seedLen_eq {n : ℕ} (hn : ready n = true) :
    seedLen n = width (aOf n) (kOf n) - 1 := by
  rw [seedLen,ite_eq_left hn,load_eq hn]
  rfl

theorem seedLen_le (n : ℕ) : seedLen n ≤ n := by
  by_cases hn : ready n = true
  · rw [seedLen_eq hn]
    exact (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_right _ (by positivity)).trans (fits hn))
  · simp [seedLen,hn]

def witness (n : ℕ) (A : Finset (Fin n)) : Prop := eval (generate n) (coalitionBits A) = true

def samplePos (n : ℕ) (s : Bits (seedLen n)) := coalition n (List.ofFn s)
def sampleNeg (n : ℕ) (s : Bits (seedLen n)) := (samplePos n s)ᶜ

theorem samplePos_authorized (n : ℕ) (s : Bits (seedLen n)) (hn : 0 < n) :
    witness n (samplePos n s) := by
  unfold witness Separator.generate samplePos coalition
  by_cases h : ready n = true
  · rw [ite_eq_left h,ite_eq_left h,load_eq h]
    exact ((familyRep (aOf n) (kOf n)).separates (validTable _ _) s (fits h)).1
  · rw [ite_eq_right h,ite_eq_right h]
    simp [mem_step, -List.getD_eq_getElem?_getD,coalitionBits_read]
    exact ⟨⟨0,hn⟩,rfl⟩

theorem sampleNeg_unauthorized (n : ℕ) (s : Bits (seedLen n)) :
    ¬ witness n (sampleNeg n s) := by
  unfold witness Separator.generate sampleNeg samplePos coalition
  by_cases h : ready n = true
  · rw [ite_eq_left h,ite_eq_left h,load_eq h]
    exact Bool.eq_false_iff.mp
      ((familyRep (aOf n) (kOf n)).separates (validTable _ _) s (fits h)).2
  · rw [ite_eq_right h,ite_eq_right h]
    simp [mem_step, -List.getD_eq_getElem?_getD,coalitionBits_read]

open scoped Classical in
theorem sampleWords :
    ∀ᶠ n : ℕ in atTop, ∃ (e : (family (aOf n) (kOf n)).Party ↪ Fin n)
      (d : Bits (seedLen n) ≃ (family (aOf n) (kOf n)).Seed), ∀ s,
      samplePos n s = ((family (aOf n) (kOf n)).word (d s)).map e ∧
      ((family (aOf n) (kOf n)).word (d s))ᶜ.map e ⊆ sampleNeg n s := by
  classical
  filter_upwards [ready_eventually] with n hn
  let R := familyRep (aOf n) (kOf n)
  let e := R.place (fits hn)
  let castBits := Equiv.cast (congrArg Bits (seedLen_eq hn))
  let d := castBits.trans (seedEquiv (aOf n) (kOf n))
  refine ⟨e,d,?_⟩
  intro s
  have hs : List.ofFn s = List.ofFn (castBits s) := by
    have aux {m k : ℕ} (h : m = k) (u : Bits m) :
        List.ofFn u = List.ofFn (Equiv.cast (congrArg Bits h) u) := by subst k; rfl
    exact aux (seedLen_eq hn) _
  have he : samplePos n s = ((family (aOf n) (kOf n)).word (d s)).map e := by
    rw [samplePos,coalition,ite_eq_left hn, load_eq hn,hs]
    exact R.word_eq (validTable _ _) _ (fits hn)
  refine ⟨he,?_⟩
  rw [sampleNeg,he]
  intro p hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hp
  exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hq ((Finset.mem_map' e).mp h)

end SSOWF
