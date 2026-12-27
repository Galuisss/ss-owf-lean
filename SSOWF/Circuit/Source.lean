import SSOWF.Circuit.Numerals

/-! A tape indexed from 1 to w - 1 stores all masks. The bit at a nonzero row belongs to
the last ordinary coordinate of that row. Hence a subtree only needs to reindex its tape
by inserting zeroes in a suffix. -/

noncomputable section
namespace SSOWF.Separator
open Secrets

abbrev Tape := ℕ → Bool
abbrev Source := Tape → ℕ → ℕ
abbrev Attach := ℕ → Bool → ℕ

def leftTape (w l : ℕ) (t : Tape) : Tape := fun i => t (addr w l i 0 0)
def rightTape (w l : ℕ) (t : Tape) (i : ℕ) : Tape := fun j => t (addr w l i j 0)

def leftMask (w l : ℕ) (t : Tape) (i j : ℕ) : Bits l :=
  fun d => t (addr w l i j (d.val + 1))

def rightMask (w l : ℕ) (t : Tape) (i j : ℕ) : Bits l :=
  fun d => t (addr w l i j (l + d.val + 1))

def blockValue (w l : ℕ) (put : Attach) (f : Source) (t : Tape) (i j z : ℕ) : ℕ :=
  if z = 0 then value (mask (leftMask w l t i j) (rightMask w l t i j))
  else put (if z - 1 < l then f (leftTape w l t) i else f (rightTape w l t i) j)
      (t (addr w l i j z))

def grow (w l : ℕ) (put : Attach) (f : Source) : Source := fun t u =>
  blockValue w l put f t (u / radix l / w) (u / radix l % w) (u % radix l)

def putBase (M : ℕ) : Attach := fun _ b => if b then M - 1 else 0
def putStep : Attach := fun x b => pack 4 x (2*b.toNat)
def trivialSource : Source := fun _ _ => 0
def letters (a k : ℕ) := 2*a + 2*k

def source (a : ℕ) : ℕ → Source
  | 0 => grow 1 (2*a) (putBase (2^(2*a))) trivialSource
  | k+1 => grow (width a k) (letters a k + 2) putStep (source a k)

variable {w l i j z : ℕ} {put : Attach} {f : Source} {t : Tape}

theorem grow_addr (hj : j < w) (hz : z < radix l) :
    grow w l put f t (addr w l i j z) = blockValue w l put f t i j z := by
  simp only [grow, addr, pack_div _ hz, pack_mod _ hz, pack_div _ hj, pack_mod _ hj]

@[simp] theorem grow_zero (hj : j < w) :
    grow w l put f t (addr w l i j 0) =
      value (mask (leftMask w l t i j) (rightMask w l t i j)) := by
  rw [grow_addr hj (Nat.succ_pos _), blockValue, ite_eq_left rfl]

theorem grow_ordinary {d : ℕ} (hj : j < w) (hd : d < 2*l) :
    grow w l put f t (addr w l i j (d+1)) =
      put (if d < l then f (leftTape w l t) i else f (rightTape w l t i) j)
        (t (addr w l i j (d+1))) := by
  rw [grow_addr hj (Nat.succ_lt_succ hd), blockValue, ite_eq_right (Nat.succ_ne_zero _)]
  rfl

theorem letters_succ (a k : ℕ) : letters a (k+1) = letters a k + 2 := by
  unfold letters; omega

def coord {l : ℕ} : Row l → ℕ
  | .inl (.inl d) => d.val + 1
  | .inl (.inr d) => l + d.val + 1
  | .inr () => 0

theorem coord_lt (z : Row l) : coord z < radix l := by
  rcases z with (d|d)|⟨⟩ <;> simp only [coord,radix] <;> omega

theorem coord_inj : Function.Injective (@coord l) := by
  rintro ((d|d)|⟨⟩) ((e|e)|⟨⟩) <;> simp only [coord] <;> intro h
  all_goals first | omega | (congr 2; ext; omega)

theorem coord_onto (hz : z < radix l) : ∃ r : Row l, coord r = z := by
  unfold radix at hz
  by_cases h : z = 0
  · exact ⟨.inr (), h.symm⟩
  by_cases h' : z ≤ l
  · exact ⟨.inl (.inl ⟨z - 1,by omega⟩), by simp only [coord]; omega⟩
  exact ⟨.inl (.inr ⟨z - l - 1,by omega⟩), by simp only [coord]; omega⟩

/-- A representation of a source word, with an independent relabeling in each row.
The last field ensures each used tape bit can be recovered from the decoded seed. -/
structure Representation (W : Words) (w M : ℕ) (f : Source) where
  row : W.I → ℕ
  sym : W.I → W.A → ℕ
  seed : Tape → W.Seed
  row_lt : ∀ i, row i < w
  row_inj : Function.Injective row
  row_onto : ∀ i < w, ∃ j, row j = i
  sym_lt : ∀ i x, sym i x < M
  sym_inj : ∀ i, Function.Injective (sym i)
  get : ∀ t i, f t (row i) = sym i (W.get (seed t) i)
  recover : ∀ t u, seed t = seed u → ∀ i, 0 < i → i < w → t i = u i

theorem recoverMask {t u : Tape}
    (hr : leftMask w l t i j = leftMask w l u i j)
    (hs : rightMask w l t i j = rightMask w l u i j)
    (hz : 0 < z) (h : z < radix l) : t (addr w l i j z) = u (addr w l i j z) := by
  unfold radix at h
  by_cases h' : z ≤ l
  · have he := congrFun hr ⟨z-1,by omega⟩
    simp only [leftMask, Nat.sub_add_cancel hz] at he
    exact he
  · have he := congrFun hs ⟨z-l-1,by omega⟩
    simp only [rightMask, show l + (z-l-1) + 1 = z by omega] at he
    exact he

def baseRep (l : ℕ) :
    Representation (base l) (radix l) (2^l)
      (grow 1 l (putBase (2^l)) trivialSource) where
  row := coord
  sym _ := value
  seed t := (leftMask 1 l t 0 0, rightMask 1 l t 0 0)
  row_lt := coord_lt
  row_inj := coord_inj
  row_onto _ := coord_onto
  sym_lt _ := value_lt
  sym_inj _ := value_inj
  get := by
    intro t i
    change Row l at i
    have e : coord i = addr 1 l 0 0 (coord i) := by simp [addr,pack]
    simp only [base]
    conv_lhs => rw [e, grow_addr (by decide) (coord_lt i)]
    rcases i with (d|d)|⟨⟩
    · simp only [block,coord,blockValue,Nat.succ_ne_zero,ite_false,putBase,value_const]
      rfl
    · simp only [block,coord,blockValue,Nat.succ_ne_zero,ite_false,putBase,value_const]
      rfl
    · rfl
  recover := by
    intro t u h z hz h'
    have he := recoverMask (congrArg Prod.fst h) (congrArg Prod.snd h) hz h'
    simpa [addr,pack] using he

end SSOWF.Separator
