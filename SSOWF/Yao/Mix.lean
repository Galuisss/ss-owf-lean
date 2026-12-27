import SSOWF.Yao.Dealer

/-! Independently replace selected rows of a uniform table by fresh translated rows.
The proof is a coordinatewise bijection on two arrays. -/

namespace SSOWF.Yao
open Cslib Cslib.BitString Cslib.Probability

abbrev Rows (m n : ℕ) := Fin m → BitString n

def exchange (m n : ℕ) (use : ℕ → Bool) (shift : ℕ → Word) :
    Equiv.Perm (Rows m n × Rows m n) where
  toFun p := (fun i => if use i then p.1 i + ofList n (shift i) else p.2 i,
    fun i => if use i then p.2 i else p.1 i)
  invFun p := (fun i => if use i then p.1 i - ofList n (shift i) else p.2 i,
    fun i => if use i then p.2 i else p.1 i)
  left_inv p := by
    apply Prod.ext <;> funext i <;> cases h : use i <;> simp [h]
  right_inv p := by
    apply Prod.ext <;> funext i <;> cases h : use i <;> simp [h]

def mix (m n : ℕ) (use : ℕ → Bool) (shift : ℕ → Word) (fresh old : Word) : Word :=
  List.ofFn (blocksEquiv.symm ((exchange m n use shift)
    (block (ofList (m*n) fresh), block (ofList (m*n) old))).1)

lemma mix_row {m n i : ℕ} (hi : i < m) (use : ℕ → Bool) (shift : ℕ → Word)
    (fresh old : Word) :
    listRow n i (mix m n use shift fresh old) =
      if use i then listXor n [listRow n i fresh, shift i] else listRow n i old := by
  rw [mix, ofFn_blocksEquiv_symm, listRow_flatten_ofFn _ (fun _ => List.length_ofFn) ⟨i,hi⟩]
  simp only [exchange, Equiv.coe_fn_mk]
  split
  · rw [listXor_pair, listRow_eq_ofFn n ⟨i,hi⟩, ofList_ofFn]
  · exact (listRow_eq_ofFn n ⟨i,hi⟩ old).symm

lemma uniform_mix (m n : ℕ) (use : ℕ → Bool) (shift : ℕ → Word) :
    (uniformList (m*n)).bind (fun x => (uniformList (m*n)).map (mix m n use shift x)) =
      uniformList (m*n) := by
  let readRows := fun s : Word => block (m := m) (ofList (m*n) s)
  let pack := fun p : Rows m n × Rows m n => List.ofFn (blocksEquiv.symm p.1)
  have pair : (uniformList (m*n)).bind (fun x =>
      (uniformList (m*n)).map (fun y => (readRows x, readRows y))) =
      PMF.uniformOfFintype (Rows m n × Rows m n) := by
    rw [← PMF.uniformOfFintype_prod, show PMF.uniformOfFintype (Rows m n) = (uniformList (m*n)).map readRows from
      (uniformList_blocks m n).symm]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  have unpack : (PMF.uniformOfFintype (Rows m n × Rows m n)).map pack = uniformList (m*n) := by
    have he := PMF.uniformOfFintype_map_equiv
      (blocksEquiv.symm : Rows m n ≃ BitString (m*n))
    rw [← PMF.uniformOfFintype_prod]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, pack]
    simpa [PMF.map, Function.comp_def, uniformList] using congrArg (PMF.map List.ofFn) he
  have hb := congrArg (PMF.map pack) (PMF.uniformOfFintype_map_equiv (exchange m n use shift))
  rw [unpack, ← pair] at hb
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def] at hb
  exact hb

end SSOWF.Yao
