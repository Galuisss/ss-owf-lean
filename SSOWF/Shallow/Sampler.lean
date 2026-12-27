import SSOWF.Shallow.Witness

/-! Sampling reads the same shortened table as the circuit generator. The public
selector is inserted after embedding the smaller positive or negative sample. -/

namespace SSOWF.Shallow
open Secrets Separator Filter Turing.MultiTapeTM
open Linear (selector emb common)

def sample (negative : Bool) (g : ℕ → ℕ) (n : ℕ) (s : Bits (coins g n)) : Finset (Fin n) :=
  if h : 4 ≤ n then
    (if negative then (innerPos g n s)ᶜ else innerPos g n s).map (emb h)
  else if negative then ∅ else Finset.univ

abbrev pos := sample false
abbrev neg := sample true

def pick (g : ℕ → ℕ) (n : ℕ) (s : Word) (i : ℕ) : Bool :=
  selected (plan g n).alph (plan g n).entries s i

def draw (negative : Bool) (g : ℕ → ℕ) (p : ℕ × Word) : Word :=
  (List.range p.1).map fun i =>
    if 4 ≤ p.1 then (decide (i < Linear.size p.1) && (negative ^^ pick g p.1 p.2 i)) ||
      (i == p.1-2)
    else !negative

variable {g : ℕ → ℕ} {n : ℕ}

theorem pick_time (hg : ComputableInPolyTime g encUnary encNat) :
    ComputableInPolyTime (fun p : (ℕ × Word) × ℕ => pick g p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encBits) encUnary) encBool := by
  open ComputableInPolyTime in
    have h := fst (encProd encUnary encBits) encUnary
    have i := snd (encProd encUnary encBits) encUnary
    exact selected_time.comp ((((plan_time hg).comp h.fst').prod h.snd').prod i)

theorem draw_time (hg : ComputableInPolyTime g encUnary encNat) (negative : Bool) :
    ComputableInPolyTime (draw negative g) (encProd encUnary encBits) encBits := by
  have := pick_time hg
  unfold draw
  apply ComputableInPolyTime.mapToBitsWithInput (enc := encUnary)
  · polytime
  · polytime

private theorem mem_sample (hn : 4 ≤ n) (negative : Bool) (s : Bits (coins g n)) (i : Fin n) :
    i ∈ sample negative g n s ↔
      i.val < Linear.size n ∧ (negative ^^ pick g n (List.ofFn s) i.val) = true := by
  have spec (j : Fin (Linear.size n)) :
      j ∈ (if negative then (innerPos g n s)ᶜ else innerPos g n s) ↔
        (negative ^^ pick g n (List.ofFn s) j.val) = true := by
    cases negative <;> simp [pick,innerPos,positive]
  simp only [sample,dite_eq_left hn,Finset.mem_map,spec]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.isLt,hj⟩
  · exact fun ⟨hi,h⟩ => ⟨⟨i.val,hi⟩,h,rfl⟩

theorem draw_bits (negative : Bool) (g : ℕ → ℕ) (n : ℕ) (s : Bits (coins g n)) :
    draw negative g (n,List.ofFn s) = coalitionBits (sample negative g n s ∪ common n) := by
  unfold draw coalitionBits
  apply List.ext_getElem (by simp)
  intro i hi hi'
  simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
  by_cases hn : 4 ≤ n
  · rw [Bool.eq_iff_iff]
    simp only [ite_eq_left hn,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      beq_iff_eq,Finset.mem_union,mem_sample hn,common,dite_eq_left hn,Finset.mem_singleton,
      Fin.ext_iff,selector]
  · cases negative <;> simp [sample,common,hn]

def sampler (hg : ComputableInPolyTime g encUnary encNat) : Sampler where
  size := coins g
  run n s := draw true g (n,s)
  size_time := coins_time hg
  run_time := draw_time hg true

theorem accepts (g : ℕ → ℕ) (n : ℕ) (hp : 0 < n) (s : Bits (coins g n)) :
    witness g n (pos g n s ∪ common n) := by
  by_cases hn : 4 ≤ n
  · unfold pos sample Linear.common
    rw [dite_eq_left hn,dite_eq_left hn,lifted_iff]
    exact (core_separates g n s).1
  · simpa only [witness,generate,ite_eq_right hn,Linear.witness,pos,sample,dite_eq_right hn,
      Linear.pos,Linear.sample] using Linear.accepts n hp (fun _ => false)

theorem rejects (g : ℕ → ℕ) (n : ℕ) (s : Bits (coins g n)) :
    ¬witness g n (neg g n s ∪ common n) := by
  by_cases hn : 4 ≤ n
  · unfold neg sample Linear.common
    rw [dite_eq_left hn,dite_eq_left hn,lifted_iff]
    exact Bool.eq_false_iff.mp (core_separates g n s).2
  · simpa only [witness,generate,ite_eq_right hn,Linear.witness,neg,sample,dite_eq_right hn,
      Linear.neg,Linear.sample] using Linear.rejects n (fun _ => false)

theorem sample_representation (g : ℕ → ℕ) (n : ℕ) (hn : 4 ≤ n) :
    Samples (family (base n) (level g n)) (pos g n) (neg g n) := by
  classical
  let R := familyRep (base n) (level g n)
  let e := R.place (fits g n)
  let d := seedEquiv (base n) (level g n)
  refine ⟨e.trans (emb hn),d,?_⟩
  intro t
  have he : innerPos g n t = ((family (base n) (level g n)).word (d t)).map e :=
    R.word_eq (validTable _ _) _ (fits g n)
  simp only [pos,neg,sample,dite_eq_left hn,Bool.false_eq_true,ite_false,ite_true,he]
  constructor
  · rw [Finset.map_map]; rfl
  · rw [← Finset.map_map,Finset.map_subset_map]
    intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp hj
    exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp hq ((Finset.mem_map' e).mp h)

theorem samples (g : ℕ → ℕ) : ∀ᶠ n in atTop,
    Samples (family (aOf (Linear.size n)) (level g n)) (pos g n) (neg g n) := by
  filter_upwards [eventually_ge_atTop 4,Linear.size_tendsto.eventually ready_eventually]
    with n hn hr
  have he : base n = aOf (Linear.size n) := by rw [base,paramA,ite_eq_left hr]
  rw [← he]
  exact sample_representation g n hn

def signedWitness (hg : ComputableInPolyTime g encUnary encNat) (hlim : Tendsto g atTop atTop) :
    Padded (witness g) where
  size := Linear.size
  grows := Linear.size_tendsto
  lower := ⟨12,Linear.size_lower⟩
  level := level g
  deep := level_deep hlim
  capped := capped g
  sampler := sampler hg
  common := common
  pos := pos g
  neg := neg g
  run := Eventually.of_forall fun n t => draw_bits true g n t
  accepts := (eventually_gt_atTop 0).mono fun n hn => accepts g n hn
  rejects := Eventually.of_forall (rejects g)
  samples := samples g

end SSOWF.Shallow
