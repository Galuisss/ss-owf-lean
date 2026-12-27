import SSOWF.Yao.Dealer

/-! Decode in increasing vertex order. The accumulator has one slot per processed
vertex. Only slots marked live are consulted by the selected rule. -/

namespace SSOWF.Yao.Network
open Cslib Cslib.BitString Turing.MultiTapeTM

variable {G : AccessFamily} (W : Network G)

/-- Typed input consisting of the security parameter, coalition, ciphertexts and visible shares. -/
abbrev Readout := ℕ × Word × List Word × List Word
abbrev encReadout :=
  encProd encUnary (encProd encBits (encProd (encList encBits) (encList encBits)))

def enabled (n : ℕ) (A : Word) (i r : ℕ) : Bool :=
  W.target n r == i && (List.range (W.nodes n)).all fun j => !W.uses n r j || W.live n A j

def choose (n : ℕ) (A : Word) (i : ℕ) : ℕ :=
  ((List.range (W.count n)).find? (W.enabled n A i)).getD 0

theorem enabled_iff (n : ℕ) (A : Word) (i r : ℕ) :
    W.enabled n A i r = true ↔ W.target n r = i ∧
      ∀ j < W.nodes n, W.uses n r j = true → W.live n A j = true := by
  simp only [enabled,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range]
  apply and_congr_right'
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  cases W.uses n r j <;> simp

theorem choose_spec {n : ℕ} (A : Finset (Fin n)) {i : ℕ} (hi : n ≤ i) (hi' : i ≤ W.nodes n)
    (h : W.live n (coalitionBits A) i = true) :
    let r := W.choose n (coalitionBits A) i
    r < W.count n ∧ W.target n r = i ∧
      ∀ j < W.nodes n, W.uses n r j = true → W.live n (coalitionBits A) j = true := by
  obtain ⟨r,hr,ht,hu⟩ := (W.live_aux n A i hi hi').mp h
  have hsome : ((List.range (W.count n)).find? (W.enabled n (coalitionBits A) i)).isSome := by
    exact List.find?_isSome.mpr ⟨r,List.mem_range.mpr hr,(W.enabled_iff ..).mpr ⟨ht,hu⟩⟩
  obtain ⟨q,hq⟩ := Option.isSome_iff_exists.mp hsome
  simp only [choose,hq,Option.getD_some]
  exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some hq),(W.enabled_iff ..).mp (List.find?_some hq)⟩

def recoverOne (gen : Word → Word) (p : Readout) (acc : List Word) : Word :=
  let n := p.1
  let i := acc.length
  if i < n then (p.2.2.2.getD i []).take n
  else
    let r := W.choose n p.2.1 i
    listXor n [W.maskRow n r (fun j => gen (acc.getD j [])), p.2.2.1.getD r []]

def push (gen : Word → Word) (p : Readout) (acc : List Word) : List Word :=
  acc ++ [W.recoverOne gen p acc]

def recover (gen : Word → Word) (p : Readout) : Bool :=
  let N := W.nodes p.1
  let acc := (W.push gen p)^[N+1] []
  (acc.getD N []).getD 0 false

theorem choose_time : ComputableInPolyTime
    (fun p : ℕ × Word × ℕ => W.choose p.1 p.2.1 p.2.2)
    (encProd encUnary (encProd encBits encUnary)) encUnary := by
  have := W.nodes_time
  have := W.count_time
  have := W.target_time
  have := W.uses_time
  have := W.live_time
  realize_ppt [choose,enabled]

theorem push_time (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (fun p : Readout × List Word => W.push gen p.1 p.2)
      (encProd encReadout (encList encBits)) (encList encBits) := by
  have := W.nodes_time
  have := W.uses_time
  have := W.choose_time
  realize_ppt [push,recoverOne,maskRow,encReadout]

theorem push_bound (gen : Word → Word) (p : Readout) (acc : List Word) :
    (encList encBits (W.push gen p acc)).length ≤
      (encList encBits acc).length + (2*p.1+1) := by
  have h : (W.recoverOne gen p acc).length ≤ p.1 := by
    unfold recoverOne
    dsimp only
    split <;> simp
  simp only [push,encList_append,encList_cons,encList_nil,List.append_nil,
    List.length_append,length_delimit,encBits_apply]
  omega

theorem recover_time (gen : Word → Word) (hg : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime (W.recover gen) encReadout encBool := by
  have hn := W.nodes_time
  have hs : ComputableInPolyTime (fun p : Readout => W.nodes p.1) encReadout encUnary := by
    polytime [encReadout]
  have hc := ComputableInPolyTime.unary_add' hs (ComputableInPolyTime.const 1)
  have hacc := ComputableInPolyTime.iterateWithInput_of_bounded_growth
    (step := W.push gen) hc (ComputableInPolyTime.const []) (W.push_time gen hg)
    (growth := fun p => 2*p.1+1) ⟨ComputableInPolyTime.polyBounded (by polytime [encReadout]),
      W.push_bound gen⟩
  exact ComputableInPolyTime.bitsGetDWithInput (ComputableInPolyTime.listGetDWithInput
    hacc hs []) (ComputableInPolyTime.const 0) false

end SSOWF.Yao.Network
