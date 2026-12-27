import Words.Construction

/-! Explicit layered monotone circuits. In each layer a rule is an AND of input wires and
wires of the previous layer. All rules with the same output label feed an OR gate. The
initial layer is empty, and wire zero is read in the last layer. Empty AND and OR gates
give the constants. -/

namespace SSOWF

def coalitionBits {n : ℕ} (A : Finset (Fin n)) : List Bool :=
  List.ofFn fun i => decide (i ∈ A)

theorem coalitionBits_read {n : ℕ} (A : Finset (Fin n)) (i : ℕ) :
    (coalitionBits A).getD i false = true ↔ ∃ j ∈ A, j.val = i := by
  unfold coalitionBits
  rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split
  · next h =>
    simp only [Option.getD_some,decide_eq_true_eq]
    exact ⟨fun hj => ⟨⟨i, h⟩, hj, rfl⟩, by rintro ⟨j,hj,rfl⟩; exact hj⟩
  · next h => exact iff_of_false (by decide) (by rintro ⟨j,_,rfl⟩; exact h j.isLt)

@[simp] theorem coalitionBits_fin {n : ℕ} (A : Finset (Fin n)) (i : Fin n) :
    (coalitionBits A).getD i.val false = true ↔ i ∈ A := by
  rw [coalitionBits_read]
  exact ⟨by rintro ⟨j,hj,e⟩; rwa [← Fin.ext e], fun hi => ⟨i,hi,rfl⟩⟩

namespace MonotoneCircuit

abbrev Rule := ℕ × List ℕ × List ℕ
abbrev Layer := List Rule
abbrev Code := List Layer

def step (x : List Bool) (active : List ℕ) (L : Layer) : List ℕ :=
  (L.filter fun r =>
    (r.2.1.all fun i => x.getD i false) &&
    (r.2.2.all fun j => active.any fun k => k == j)).map Prod.fst

theorem mem_step {x : List Bool} {a : List ℕ} {L : Layer} {i : ℕ} :
    i ∈ step x a L ↔ ∃ r ∈ L, r.1 = i ∧ (∀ j ∈ r.2.1, x.getD j false = true) ∧
      ∀ j ∈ r.2.2, j ∈ a := by
  simp only [step, List.mem_map, List.mem_filter, Bool.and_eq_true, List.all_eq_true,
    List.any_eq_true, beq_iff_eq, exists_eq_right]
  exact ⟨fun ⟨r,⟨hr,h⟩,e⟩ => ⟨r,hr,e,h⟩, fun ⟨r,hr,e,h⟩ => ⟨r,⟨hr,h⟩,e⟩⟩

def eval (C : Code) (x : List Bool) : Bool :=
  (C.foldl (step x) []).any fun i => i == 0

@[simp] theorem eval_true {C : Code} {x : List Bool} :
    eval C x = true ↔ 0 ∈ C.foldl (step x) [] := by simp [eval]

theorem eval_mono (C : Code) {n : ℕ} {A B : Finset (Fin n)} (h : A ⊆ B)
    (ha : eval C (coalitionBits A) = true) : eval C (coalitionBits B) = true := by
  rw [eval_true] at ha ⊢
  suffices ∀ i, i ∈ C.foldl (step (coalitionBits A)) [] →
      i ∈ C.foldl (step (coalitionBits B)) [] from this _ ha
  clear ha
  induction C using List.reverseRecOn with
  | nil => simp
  | append_singleton C L ih =>
    intro i
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, mem_step]
    rintro ⟨r,hr,e,hx,hw⟩
    refine ⟨r,hr,e,?_,fun j hj => ih j (hw _ hj)⟩
    intro j hj
    obtain ⟨k,hk,ek⟩ := (coalitionBits_read _ _).mp (hx j hj)
    exact (coalitionBits_read _ _).mpr ⟨k,h hk,ek⟩

/-- An upper bound on the binary gates obtained by chaining each AND and each group of ORs. -/
def gateCount (C : Code) : ℕ :=
  (C.map fun L => (L.map fun r => r.2.1.length + r.2.2.length + 1).sum).sum

end MonotoneCircuit
end SSOWF
