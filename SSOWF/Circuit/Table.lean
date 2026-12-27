import SSOWF.Circuit.Source

/-! Each table entry is a wire, a row, a tag and its alternatives. An alternative lists
a terminal symbol, the mask tests for sampling it, and the predecessor wires for its AND.
The generator enumerates both masks, so there is no need for a separate OR per mask bit.
Tests are used solely by the sampler and are erased by the circuit compiler. -/

namespace SSOWF.Separator
open Secrets

abbrev Test := ℕ × Bool
abbrev Tag := List Test
abbrev Alt := ℕ × Tag × List ℕ
abbrev Entry := (ℕ × ℕ) × Tag × List Alt
abbrev Table := List Entry

abbrev Alt.sym (a : Alt) := a.1
abbrev Alt.tests (a : Alt) := a.2.1
abbrev Alt.refs (a : Alt) := a.2.2

abbrev Entry.wire (a : Entry) := a.1.1
abbrev Entry.row (a : Entry) := a.1.2
abbrev Entry.tag (a : Entry) := a.2.1
abbrev Entry.alts (a : Entry) := a.2.2

/-- Insert a suffix of final coordinates on a left or right subtree. -/
def liftIndex (w l i : ℕ) (left : Bool) (p : ℕ) : ℕ :=
  if left then addr w l p 0 0 else addr w l i p 0

def liftTag (w l i : ℕ) (left : Bool) (xs : Tag) : Tag :=
  xs.map fun p => (liftIndex w l i left p.1, p.2)

def bothTags (w l : ℕ) (a b : Entry) : Tag :=
  liftTag w l a.row true a.tag ++ liftTag w l a.row false b.tag

def liftAlt (w D l : ℕ) (put : Attach) (a : Entry) (left bit : Bool) (o : Alt) : Alt :=
  (put o.sym bit, liftTag w l a.row left o.tests,
    o.refs.map (liftIndex D (2*l) a.wire left))

def ordinary (w D l : ℕ) (put : Attach) (a b : Entry) (d : ℕ) (bit : Bool) : Entry :=
  let left := decide (d < l)
  let r := addr w l a.row b.row (d+1)
  ((addr D (2*l) a.wire b.wire (digit d bit),r), (r, bit) :: bothTags w l a b,
    (if left then a.alts else b.alts).map (liftAlt w D l put a left bit))

def maskBit (l r s d : ℕ) : Bool :=
  if d < l then r.testBit d else s.testBit (d-l)

def terminalAlt (w D l : ℕ) (a b : Entry) (r s : ℕ) : Alt :=
  (r ^^^ s,
    (List.range (2*l)).map fun d => (addr w l a.row b.row (d+1), maskBit l r s d),
    (List.range (2*l)).map fun d =>
      addr D (2*l) a.wire b.wire (digit d (maskBit l r s d)))

def terminal (w D l M : ℕ) (a b : Entry) : Entry :=
  ((addr D (2*l) a.wire b.wire 0, addr w l a.row b.row 0), bothTags w l a b,
    (List.range M).flatMap fun r => (List.range M).map (terminalAlt w D l a b r))

def blockTable (w D l M : ℕ) (put : Attach) (a b : Entry) : Table :=
  terminal w D l M a b ::
    (List.range (2*l)).flatMap fun d =>
      [ordinary w D l put a b d false, ordinary w D l put a b d true]

def extend (w D l M : ℕ) (put : Attach) (T : Table) : Table :=
  T.flatMap fun a => T.flatMap fun b => blockTable w D l M put a b

def trivialEntry : Entry := ((0,0),[],[(0,[],[])])
def trivialTable : Table := [trivialEntry]

def wireCount (a : ℕ) : ℕ → ℕ
  | 0 => radix (2*(2*a))
  | k+1 => spanSize (wireCount a k) (2*(letters a k+2))

def table (a : ℕ) : ℕ → Table
  | 0 => extend 1 1 (2*a) (2^(2*a)) (putBase (2^(2*a))) trivialTable
  | k+1 => extend (width a k) (wireCount a k) (letters a k+2) (2^(letters a k+2))
      putStep (table a k)

variable {w D l M d : ℕ} {a b e : Entry} {o : Alt} {put : Attach} {T : Table}

theorem mem_terminal :
    o ∈ (terminal w D l M a b).alts ↔
      ∃ r < M, ∃ s < M, terminalAlt w D l a b r s = o := by
  simp only [Entry.alts, terminal, List.mem_flatMap, List.mem_map, List.mem_range]

theorem mem_block :
    e ∈ blockTable w D l M put a b ↔ e = terminal w D l M a b ∨
      ∃ d < 2*l, ∃ bit, e = ordinary w D l put a b d bit := by
  simp [blockTable, Bool.exists_bool]

theorem mem_extend :
    e ∈ extend w D l M put T ↔ ∃ a ∈ T, ∃ b ∈ T, e ∈ blockTable w D l M put a b := by
  simp only [extend,List.mem_flatMap]

theorem mem_extend_terminal (ha : a ∈ T) (hb : b ∈ T) :
    terminal w D l M a b ∈ extend w D l M put T :=
  mem_extend.mpr ⟨a,ha,b,hb,mem_block.mpr (.inl rfl)⟩

theorem mem_extend_ordinary (ha : a ∈ T) (hb : b ∈ T) (hd : d < 2*l) (bit : Bool) :
    ordinary w D l put a b d bit ∈ extend w D l M put T :=
  mem_extend.mpr ⟨a,ha,b,hb,mem_block.mpr (.inr ⟨d,hd,bit,rfl⟩)⟩

/-- Test a tag on a tape. -/
def Holds (t : Tape) (xs : Tag) : Prop := ∀ p ∈ xs, t p.1 = p.2

def Live (T : Table) (t : Tape) (j : ℕ) : Prop :=
  ∃ e ∈ T, e.wire = j ∧ Holds t e.tag

variable {t : Tape}

theorem holds_lift {left : Bool} {i : ℕ} {xs : Tag} :
    Holds t (liftTag w l i left xs) ↔ Holds (fun p => t (liftIndex w l i left p)) xs := by
  simp only [Holds,liftTag,List.mem_map]
  constructor
  · intro h p hp
    exact h _ ⟨p,hp,rfl⟩
  · rintro h _ ⟨p,hp,rfl⟩
    exact h _ hp

theorem holds_both :
    Holds t (bothTags w l a b) ↔
      Holds (leftTape w l t) a.tag ∧ Holds (rightTape w l t a.row) b.tag := by
  unfold bothTags
  have h (xs ys : Tag) : Holds t (xs ++ ys) ↔ Holds t xs ∧ Holds t ys := by
    simp only [Holds,List.mem_append]
    exact ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
      fun ⟨hx,hy⟩ p hp => hp.elim (hx p) (hy p)⟩
  rw [h, holds_lift, holds_lift]
  rfl

theorem holds_ordinary {bit : Bool} :
    Holds t (ordinary w D l put a b d bit).tag ↔
      t (addr w l a.row b.row (d+1)) = bit ∧ Holds t (bothTags w l a b) := by
  simp only [Holds,Entry.tag,ordinary,List.forall_mem_cons]

theorem holds_terminalAlt {r s : ℕ} :
    Holds t (terminalAlt w D l a b r s).tests ↔
      ∀ d < 2*l, t (addr w l a.row b.row (d+1)) = maskBit l r s d := by
  simp only [Holds,Alt.tests,terminalAlt,List.forall_mem_map,List.mem_range]

end SSOWF.Separator
