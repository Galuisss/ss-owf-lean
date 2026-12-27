import SSOWF.Yao.Network

/-! Number a layered circuit in topological order. The width is one more than the
encoded circuit length, so every wire label fits. Layer zero is empty. An out-of-range
input points to its permanently false wire zero. A final copy rule sends the answer to
the secret vertex. -/

namespace SSOWF.Yao.Numbering
open MonotoneCircuit Turing.MultiTapeTM

abbrev Clause := ℕ × List ℕ
abbrev encClause := encProd encUnary (encList encUnary)

/-- Capacity of each layer. -/
def stride (C : Code) := (encCode C).length + 1

def wire (n : ℕ) (C : Code) (k i : ℕ) := n + (k * stride C + i)

def nodes (n : ℕ) (C : Code) := wire n C (C.length + 1) 0

def translate (n : ℕ) (C : Code) (k : ℕ) (r : Rule) : Clause :=
  (wire n C (k+1) r.1, r.2.1.map (min n) ++ r.2.2.map (wire n C k))

def rules (n : ℕ) (C : Code) : List Clause :=
  ((List.range C.length).flatMap fun k =>
    (C.getD k []).map (translate n C k)) ++ [(nodes n C,[wire n C C.length 0])]

def rule (n : ℕ) (C : Code) (r : ℕ) := (rules n C).getD r (0,[])

def uses (n : ℕ) (C : Code) (r i : ℕ) : Bool :=
  (rule n C r).2.any fun j => j == i

def live (n : ℕ) (C : Code) (x : Word) (i : ℕ) : Bool :=
  if i < n then x.getD i false
  else eval (C.take ((i-n)/stride C) ++ [[(0,[],[(i-n)%stride C])]]) x

variable {n i j k r : ℕ} {C : Code} {x : Word} {q : Clause}

theorem stride_pos (C : Code) : 0 < stride C := Nat.succ_pos _

theorem wire_mono {k' j' : ℕ} (hi : i < stride C) (hk : k < k') :
    wire n C k i < wire n C k' j' := by
  have he := Nat.mul_le_mul_right (stride C) hk
  rw [Nat.succ_mul] at he
  unfold wire
  omega

theorem wire_ge (n : ℕ) (C : Code) (k i : ℕ) : n ≤ wire n C k i := Nat.le_add_right ..

theorem label_bound {L : Layer} {a : Rule} (hl : L ∈ C) (ha : a ∈ L) :
    a.1 < stride C ∧ ∀ i ∈ a.2.2, i < stride C := by
  have hc := SizedListEncoding.length_elem_le (encA := encLayer) (encL := encCode) C L hl
  have hr := SizedListEncoding.length_elem_le (encA := encRule) (encL := encLayer) L a ha
  simp only [encRule,length_encProd,encUnary_apply,List.length_replicate] at hr
  unfold stride
  refine ⟨by omega,?_⟩
  intro i hi
  have h := SizedListEncoding.length_elem_le (encA := encUnary) (encL := encList encUnary)
    a.2.2 i hi
  simp only [encUnary_apply,List.length_replicate] at h
  omega

theorem mem_rules : q ∈ rules n C ↔
    (∃ k < C.length, ∃ a ∈ C.getD k [], translate n C k a = q) ∨
      q = (nodes n C,[wire n C C.length 0]) := by
  simp only [rules,List.mem_append,List.mem_flatMap,List.mem_map,List.mem_range,List.mem_singleton]

theorem mem_rule (hr : r < (rules n C).length) : rule n C r ∈ rules n C := by
  rw [rule,List.getD_eq_getElem _ _ hr]
  exact List.getElem_mem hr

theorem uses_iff : uses n C r i = true ↔ i ∈ (rule n C r).2 := by
  simp [uses]

theorem ordered (hq : q ∈ rules n C) :
    n ≤ q.1 ∧ q.1 ≤ nodes n C ∧ ∀ i ∈ q.2, i < q.1 := by
  rcases mem_rules.mp hq with ⟨k,hk,a,ha,rfl⟩|rfl
  · rw [List.getD_eq_getElem _ _ hk] at ha
    have h := label_bound (List.getElem_mem hk) ha
    refine ⟨wire_ge ..,(wire_mono h.1 (Nat.succ_lt_succ hk)).le,?_⟩
    intro i hi
    rcases List.mem_append.mp hi with h'|h'
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h'
      have hpos : 0 < (k+1)*stride C := Nat.mul_pos (Nat.succ_pos _) (stride_pos _)
      change min n j < wire n C (k+1) a.1
      unfold wire
      omega
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h'
      exact wire_mono (h.2 _ hj) (Nat.lt_succ_self _)
  · refine ⟨wire_ge ..,le_rfl,?_⟩
    intro j hj
    obtain rfl := List.mem_singleton.mp hj
    exact wire_mono (stride_pos _) (Nat.lt_succ_self _)

theorem live_wire (hi : i < stride C) :
    live n C x (wire n C k i) = true ↔ i ∈ (C.take k).foldl (MonotoneCircuit.step x) [] := by
  have he := (Nat.div_mod_unique (a := wire n C k i - n) (c := i) (d := k)
    (stride_pos C)).mpr ⟨by simp only [wire,Nat.add_sub_cancel_left]; ring,hi⟩
  rw [live,ite_eq_right (not_lt.mpr (wire_ge ..)),he.1,he.2]
  simp [mem_step]

theorem live_output (n : ℕ) (C : Code) (x : Word) :
    live n C x (nodes n C) = true ↔ eval C x = true := by
  rw [nodes,live_wire (stride_pos _),List.take_of_length_le (Nat.le_succ _),eval_true]

theorem live_party (A : Finset (Fin n)) (i : ℕ) :
    live n C (coalitionBits A) (min n i) = true ↔ (coalitionBits A).getD i false = true := by
  by_cases hi : i < n
  · rw [Nat.min_eq_right hi.le,live,ite_eq_left hi]
  · rw [Nat.min_eq_left (not_lt.mp hi),List.getD_eq_default _ _ (by simp [coalitionBits]; omega)]
    have he : wire n C 0 0 = n := by simp [wire]
    have h := live_wire (k := 0) (n := n) (x := coalitionBits A) (stride_pos C)
    simpa [he] using h

def fires (n : ℕ) (C : Code) (x : Word) (q : Clause) :=
  ∀ j ∈ q.2, live n C x j = true

theorem fires_translate (A : Finset (Fin n)) (hk : k < C.length) {a : Rule}
    (ha : a ∈ C.getD k []) :
    fires n C (coalitionBits A) (translate n C k a) ↔
      (∀ j ∈ a.2.1, (coalitionBits A).getD j false = true) ∧
      ∀ j ∈ a.2.2, j ∈ (C.take k).foldl (MonotoneCircuit.step (coalitionBits A)) [] := by
  rw [List.getD_eq_getElem _ _ hk] at ha
  have h := (label_bound (List.getElem_mem hk) ha).2
  simp only [fires,translate,List.forall_mem_append,List.forall_mem_map,live_party]
  exact and_congr_right' (forall_congr' fun j => forall_congr' fun hj => live_wire (h j hj))

theorem fires_last :
    fires n C x (nodes n C,[wire n C C.length 0]) ↔ eval C x = true := by
  simp only [fires,List.forall_mem_singleton,live_wire (stride_pos C),List.take_length,eval_true]

theorem live_step (A : Finset (Fin n)) (hk : k < C.length) (hi : i < stride C) :
    live n C (coalitionBits A) (wire n C (k+1) i) = true ↔
      ∃ a ∈ C.getD k [], a.1 = i ∧ fires n C (coalitionBits A) (translate n C k a) := by
  rw [live_wire hi,List.take_succ_eq_append_getElem hk,List.foldl_append,List.foldl_cons,
    List.foldl_nil,mem_step]
  have e := List.getD_eq_getElem C [] hk
  rw [← e]
  exact exists_congr fun a => and_congr_right fun ha =>
    and_congr_right' (fires_translate A hk ha).symm

theorem fires_live (A : Finset (Fin n)) (hq : q ∈ rules n C) (h : fires n C (coalitionBits A) q) :
    live n C (coalitionBits A) q.1 = true := by
  rcases mem_rules.mp hq with ⟨k,hk,a,ha,rfl⟩|rfl
  · have he := ha
    rw [List.getD_eq_getElem _ _ hk] at he
    exact (live_step A hk (label_bound (List.getElem_mem hk) he).1).mpr ⟨a,ha,rfl,h⟩
  · exact (live_output ..).mpr (fires_last.mp h)

theorem cause (A : Finset (Fin n)) (hn : n ≤ i) (hi : i ≤ nodes n C)
    (h : live n C (coalitionBits A) i = true) :
    ∃ q ∈ rules n C, q.1 = i ∧ fires n C (coalitionBits A) q := by
  rcases hi.eq_or_lt with he|hi
  · subst i
    exact ⟨_,mem_rules.mpr (.inr rfl),rfl,fires_last.mpr ((live_output ..).mp h)⟩
  let j := (i-n) / stride C
  let a := (i-n) % stride C
  have hj : j < C.length+1 := by
    apply (Nat.div_lt_iff_lt_mul (stride_pos C)).mpr
    unfold nodes wire at hi
    omega
  have ha : a < stride C := Nat.mod_lt _ (stride_pos C)
  have e : wire n C j a = i := by
    dsimp only [wire,j,a]
    rw [mul_comm,Nat.div_add_mod,Nat.add_sub_of_le hn]
  rw [← e] at h ⊢
  clear_value j a
  cases j with
  | zero =>
    have hh := (live_wire ha).mp h
    simp at hh
  | succ k =>
    have hk := Nat.lt_of_succ_lt_succ hj
    obtain ⟨r,hr,rfl,hf⟩ := (live_step A hk ha).mp h
    exact ⟨_,mem_rules.mpr (.inl ⟨k,hk,r,hr,rfl⟩),rfl,hf⟩

theorem live_aux (A : Finset (Fin n)) (hn : n ≤ i) (hi : i ≤ nodes n C) :
    live n C (coalitionBits A) i = true ↔
      ∃ r < (rules n C).length, (rule n C r).1 = i ∧
        ∀ j < nodes n C, uses n C r j = true → live n C (coalitionBits A) j = true := by
  constructor
  · intro h
    obtain ⟨q,hq,rfl,hf⟩ := cause A hn hi h
    obtain ⟨r,hr,e⟩ := List.mem_iff_getElem.mp hq
    have he : rule n C r = q := (List.getD_eq_getElem _ _ hr).trans e
    refine ⟨r,hr,by rw [he],?_⟩
    intro j _ hu
    rw [uses_iff,he] at hu
    exact hf j hu
  · rintro ⟨r,hr,rfl,hf⟩
    refine fires_live A (mem_rule hr) fun j hj => hf _ ?_ (uses_iff.mpr hj)
    exact ((ordered (mem_rule hr)).2.2 j hj).trans_le hi

end SSOWF.Yao.Numbering
