import SSOWF.Circuit.Source
import Words.Parameters

noncomputable section
namespace SSOWF.Separator
open Secrets Fintype

variable {W : Words} {w l M : ℕ} {f : Source}

namespace Representation

variable (R : Representation W w M f)

def stepRow (l : ℕ) (p : (W.I × W.I) × Row l) : ℕ :=
  addr w l (R.row p.1.1) (R.row p.1.2) (coord p.2)

def stepSym (e : Bits (l+2) ≃ W.A × Bool × Bool)
    (p : (W.I × W.I) × Row (l+2)) (a : W.A × Bool × Bool) : ℕ :=
  match p.2 with
  | .inl (.inl _) => pack 4 (R.sym p.1.1 a.1) (pack 2 a.2.1.toNat a.2.2.toNat)
  | .inl (.inr _) => pack 4 (R.sym p.1.2 a.1) (pack 2 a.2.1.toNat a.2.2.toNat)
  | .inr _ => value (e.symm a)

def stepSeed (l : ℕ) (t : Tape) :
    W.Seed × (W.I → W.Seed) × (W.I × W.I → Bits l × Bits l) :=
  (R.seed (leftTape w l t), fun i => R.seed (rightTape w l t (R.row i)),
    fun p => (leftMask w l t (R.row p.1) (R.row p.2), rightMask w l t (R.row p.1) (R.row p.2)))

theorem stepRecover (hw : 0 < w) {t u : Tape} (h : R.stepSeed l t = R.stepSeed l u)
    (x : ℕ) (hp : 0 < x) (hx : x < spanSize w l) : t x = u x := by
  obtain ⟨i,j,z,hi,hj,hz,rfl⟩ := addr_cases hw hx
  by_cases ez : z = 0
  · subst z
    by_cases ej : j = 0
    · subst j
      have : i ≠ 0 := by rintro rfl; simp at hp
      exact R.recover _ _ (congrArg Prod.fst h) _ (Nat.pos_of_ne_zero this) hi
    · obtain ⟨a,ha⟩ := R.row_onto i hi
      have e := congrFun (congrArg (fun q => q.2.1) h) a
      simp only [stepSeed,ha] at e
      exact R.recover _ _ e j (Nat.pos_of_ne_zero ej) hj
  · obtain ⟨a,ha⟩ := R.row_onto i hi
    obtain ⟨b,hb⟩ := R.row_onto j hj
    have e := congrFun (congrArg (fun q => q.2.2) h) (a,b)
    simp only [stepSeed,ha,hb] at e
    exact recoverMask (congrArg Prod.fst e) (congrArg Prod.snd e) (Nat.pos_of_ne_zero ez) hz

private theorem twoBits_lt (b c : Bool) : pack 2 b.toNat c.toNat < 4 :=
  pack_lt b.toNat_lt c.toNat_lt

private theorem ordinary_inj (i : W.I) :
    Function.Injective (fun a : W.A × Bool × Bool =>
      pack 4 (R.sym i a.1) (pack 2 a.2.1.toNat a.2.2.toNat)) := by
  rintro ⟨x,b,c⟩ ⟨y,d,e⟩ h
  obtain ⟨h₁,h₂⟩ := (pack_eq (twoBits_lt b c) (twoBits_lt d e)).mp h
  obtain ⟨hb,hc⟩ := (pack_eq c.toNat_lt e.toNat_lt).mp h₂
  have eb : b = d := by cases b <;> cases d <;> simp_all
  have ec : c = e := by cases c <;> cases e <;> simp_all
  exact Prod.ext (R.sym_inj i h₁) (Prod.ext eb ec)

end Representation

open Representation

def stepRep (R : Representation W w (2^l) f) (hw : 0 < w)
    (e : Bits (l+2) ≃ W.A × Bool × Bool) :
    Representation (step W _ e) (spanSize w (l+2)) (2^(l+2))
      (grow w (l+2) putStep f) where
  row := R.stepRow _
  sym := R.stepSym e
  seed := R.stepSeed _
  row_lt p := addr_lt (R.row_lt _) (R.row_lt _) (coord_lt _)
  row_inj := by
    rintro ⟨⟨a,b⟩,z⟩ ⟨⟨c,d⟩,z'⟩ h
    obtain ⟨ha,hb,hz⟩ := (addr_eq (R.row_lt b) (R.row_lt d) (coord_lt z) (coord_lt z')).mp h
    exact Prod.ext (Prod.ext (R.row_inj ha) (R.row_inj hb)) (coord_inj hz)
  row_onto := by
    intro x hx
    obtain ⟨i,j,z,hi,hj,hz,rfl⟩ := addr_cases hw hx
    obtain ⟨a,rfl⟩ := R.row_onto i hi
    obtain ⟨b,rfl⟩ := R.row_onto j hj
    obtain ⟨r,rfl⟩ := coord_onto hz
    exact ⟨((a,b),r),rfl⟩
  sym_lt := by
    rintro ⟨⟨a,b⟩,(d|d)|⟨⟩⟩ ⟨x,c,d'⟩
    · rw [pow_add]
      exact pack_lt (R.sym_lt a x) (twoBits_lt c d')
    · rw [pow_add]
      exact pack_lt (R.sym_lt b x) (twoBits_lt c d')
    · exact value_lt (e.symm (x,c,d'))
  sym_inj := by
    rintro ⟨⟨a,b⟩,(d|d)|⟨⟩⟩
    · exact R.ordinary_inj a
    · exact R.ordinary_inj b
    · exact value_inj.comp e.symm.injective
  get := by
    rintro t ⟨⟨a,b⟩,(d|d)|⟨⟩⟩
    · simp only [stepRow,coord,grow_ordinary (R.row_lt b) (show d.val < 2*(l+2) by omega),
        d.isLt,ite_true,R.get,stepSym,step,stepSeed,block,leftMask,putStep,pack,
        Bool.toNat_false,Nat.add_zero,Nat.mul_comm 2]
    · simp only [stepRow,coord,grow_ordinary (R.row_lt b) (show l+2+d.val < 2*(l+2) by omega),
        show ¬(l+2+d.val < l+2) by omega,ite_false,R.get,stepSym,step,stepSeed,block,
        rightMask,putStep,pack,Bool.toNat_false,Nat.add_zero,Nat.mul_comm 2]
    · simp only [stepRow,coord,grow_zero (R.row_lt b),stepSym,step,stepSeed,block,
        Equiv.symm_apply_apply]
  recover _ _ h := R.stepRecover hw h

def familyRep (a : ℕ) : (k : ℕ) →
    Representation (family a k) (width a k) (2^letters a k) (source a k)
  | 0 => baseRep (2*a)
  | k+1 => by
    rw [width, sq, source, letters_succ]
    exact stepRep (familyRep a k) (width_pos a k) (code (alphabet a k))

theorem seed_card (a k : ℕ) : card (family a k).Seed = 2^(width a k - 1) := by
  classical
  induction k with
  | zero =>
    change card (Bits (2*a) × Bits (2*a)) = _
    simp [Bits,width,two_mul,pow_add]
  | succ k ih =>
    let W := family a k
    let l := letters a k + 2
    change card (W.Seed × (W.I → W.Seed) × (W.I × W.I → Bits l × Bits l)) = _
    simp only [W, card_prod, card_fun, Bits, card_bool, card_fin, rows, ih]
    rw [width, sq, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have hw := width_pos a k
    have hx : width a k - 1 + 1 = width a k := by omega
    dsimp [l,letters]
    apply Nat.eq_sub_of_add_eq
    nlinarith [congrArg (fun x => (1 + width a k) * x) hx]

def tapeOf {k : ℕ} (s : Bits k) : Tape := fun i => (List.ofFn s).getD (i-1) false

theorem tapeOf_read {k : ℕ} (s : Bits k) (i : Fin k) : tapeOf s (i.val+1) = s i := by
  simp [tapeOf, List.getD_eq_getElem?_getD]

def seedEquiv (a k : ℕ) : Bits (width a k - 1) ≃ (family a k).Seed :=
  let R := familyRep a k
  Equiv.ofBijective (fun s => R.seed (tapeOf s))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro s t h
      funext i
      rw [← tapeOf_read s i, ← tapeOf_read t i]
      exact R.recover _ _ h _ (by omega) (by omega),
      by rw [seed_card]; simp [Bits]⟩)

end SSOWF.Separator
