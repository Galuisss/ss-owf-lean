import SSOWF.Circuit.Syntax

/-! Mixed-radix coordinates. The final row is numbered zero, so replacing a final
coordinate by an ordinary coordinate and zeroing the suffix increases the number. -/

noncomputable section
namespace SSOWF.Separator
open Secrets

def pack (n x y : ℕ) := x * n + y

variable {n m i j x y : ℕ}

theorem pack_lt (hx : x < m) (hy : y < n) : pack n x y < m * n := by
  unfold pack
  have h := Nat.mul_le_mul_right n hx
  rw [Nat.succ_mul] at h
  omega

theorem pack_div (x : ℕ) (hy : y < n) : pack n x y / n = x :=
  ((Nat.div_mod_unique (by omega : 0 < n)).mpr
    ⟨by unfold pack; rw [mul_comm n, add_comm], hy⟩).1

theorem pack_mod (x : ℕ) (hy : y < n) : pack n x y % n = y :=
  ((Nat.div_mod_unique (by omega : 0 < n)).mpr
    ⟨by unfold pack; rw [mul_comm n, add_comm], hy⟩).2

theorem pack_eq (hi : i < n) (hj : j < n) :
    pack n x i = pack n y j ↔ x = y ∧ i = j := by
  constructor
  · intro h
    exact ⟨by rw [← pack_div x hi, h, pack_div y hj], by rw [← pack_mod x hi, h, pack_mod y hj]⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem pack_incr {i' j' : ℕ} (h : i < i') (hj : j < n) :
    pack n i j < pack n i' j' :=
  lt_of_lt_of_le (pack_lt h hj) (Nat.le_add_right ..)

def radix (l : ℕ) := 2*l + 1
def spanSize (w l : ℕ) := w*w*radix l
def addr (w l i j z : ℕ) := pack (radix l) (pack w i j) z

variable {w l i' j' z z' : ℕ}

theorem addr_lt (hi : i < w) (hj : j < w) (hz : z < radix l) :
    addr w l i j z < spanSize w l := pack_lt (pack_lt hi hj) hz

theorem addr_eq (hj : j < w) (hj' : j' < w) (hz : z < radix l) (hz' : z' < radix l) :
    addr w l i j z = addr w l i' j' z' ↔ i = i' ∧ j = j' ∧ z = z' := by
  rw [addr, addr, pack_eq hz hz', pack_eq hj hj', and_assoc]

theorem addr_incr_left (hi : i < i') (hj : j < w) (hz : z < radix l) :
    addr w l i j z < addr w l i' j' z' :=
  pack_incr (pack_incr hi hj) hz

theorem addr_incr_right (hj : j < j') (hz : z < radix l) :
    addr w l i j z < addr w l i j' z' :=
  pack_incr (Nat.add_lt_add_left hj _) hz

theorem addr_cases (hw : 0 < w) (hx : x < spanSize w l) :
    ∃ i j z, i < w ∧ j < w ∧ z < radix l ∧ x = addr w l i j z := by
  have hb : 0 < radix l := Nat.succ_pos _
  have hd := (Nat.div_lt_iff_lt_mul hb).mpr hx
  refine ⟨_,_,_,(Nat.div_lt_iff_lt_mul hw).mpr hd,
    Nat.mod_lt (x / radix l) hw, Nat.mod_lt x hb, ?_⟩
  simp only [addr, pack, Nat.mul_comm _ w, Nat.mul_comm _ (radix l),
    Nat.div_add_mod]

@[simp] theorem addr_zero (w l : ℕ) : addr w l 0 0 0 = 0 := by simp [addr, pack]

def bitEquiv (l : ℕ) : Fin (2^l) ≃ Bits l :=
  Equiv.ofBijective (fun x i => x.val.testBit i.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y h
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < l
      · exact congrFun h ⟨i,hi⟩
      · have he := Nat.pow_le_pow_right (n := 2) (by decide) (le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (x.isLt.trans_le he), Nat.testBit_lt_two_pow (y.isLt.trans_le he)],
      by simp [Bits]⟩)

def value {l : ℕ} (r : Bits l) := ((bitEquiv l).symm r).val

theorem value_lt (r : Bits l) : value r < 2^l := ((bitEquiv l).symm r).isLt

theorem value_inj : Function.Injective (@value l) :=
  fun _ _ h => (bitEquiv l).symm.injective (Fin.ext h)

theorem value_bit (r : Bits l) (i : Fin l) : (value r).testBit i.val = r i :=
  congrFun ((bitEquiv l).apply_symm_apply r) i

theorem value_of_bits {r : Bits l} (hx : x < 2^l)
    (h : ∀ i : Fin l, x.testBit i.val = r i) : x = value r := by
  have he : (bitEquiv l) ⟨x,hx⟩ = r := funext h
  rw [← he]
  exact congrArg Fin.val ((bitEquiv l).symm_apply_apply ⟨x,hx⟩).symm

theorem value_const (l : ℕ) (b : Bool) :
    value (fun _ : Fin l => b) = (if b then 2^l - 1 else 0) := by
  have h : 0 < 2^l := by positivity
  cases b <;> apply Eq.symm <;> apply value_of_bits (by simp)
  · simp
  · intro i; simp [Nat.testBit_two_pow_sub_one, i.isLt]

theorem value_mask (r s : Bits l) :
    value (mask r s) = value r ^^^ value s := by
  symm
  apply value_of_bits (Nat.xor_lt_two_pow (value_lt r) (value_lt s))
  intro i
  rw [Nat.testBit_xor, value_bit r i, value_bit s i]
  rfl

def digit (d : ℕ) (b : Bool) := pack 2 d b.toNat + 1

theorem digit_lt {d : ℕ} (hd : d < 2*l) (b : Bool) : digit d b < radix (2*l) := by
  have := b.toNat_lt
  unfold digit pack radix
  omega

theorem digit_eq {d d' : ℕ} {b b' : Bool} :
    digit d b = digit d' b' ↔ d = d' ∧ b = b' := by
  simp only [digit, Nat.add_right_cancel_iff, pack_eq b.toNat_lt b'.toNat_lt]
  cases b <;> cases b' <;> simp

end SSOWF.Separator
