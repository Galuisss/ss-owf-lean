import SSOWF.Grid.Model
import SSOWF.Grid.Lift

/-! The adversary may be legal only on its chosen sequence of lengths. Outside that
sequence the simulation checks the choice and uses the empty forbidden set on failure. -/

noncomputable section
namespace SSOWF.Grid.Lift
open Secrets Cslib Cslib.Crypto Turing.MultiTapeTM Filter

variable {G : AccessFamily} (L : Lift G)

lemma indexed (p : Param) (A : Finset (Fin p.2)) :
    ∃ B : Finset (Fin (index p)),
      coalitionBits B = augment (index p) p.2 (coalitionBits A) ∧
      (L.H (index p) B ↔ G p.2 A) := by
  have h := L.equiv (index p) (Nat.succ_pos _)
  rw [count_index] at h
  exact h A

def decideSet : ℕ × Word → Bool := L.mp.polyTime.choose

lemma decide_time : ComputableInPolyTime L.decideSet (encProd encUnary encBits) encBool :=
  L.mp.polyTime.choose_spec.1

lemma decide_correct (m : ℕ) (B : Finset (Fin m)) :
    L.decideSet (m,coalitionBits B) = true ↔ L.H m B := L.mp.polyTime.choose_spec.2 m B

def proposal (s : Sampler) (m : ℕ) (x : Word) :=
  augment m (count m) (s.run (decode m) x)

def screen (s : Sampler) (m : ℕ) (x : Word) :=
  let B := proposal s m x
  if L.decideSet (m,B) then List.replicate m false else B

def adapt (s : Sampler) : SSOWF.Sampler where
  size m := s.size (decode m)
  run := L.screen s
  size_time := s.size_time.comp decode_time
  run_time := by
    have := L.decide_time
    have := s.run_time
    have := augment_time
    realize_ppt [screen, proposal]

lemma always_legal (s : Sampler) : (L.adapt s).Legal L.H := by
  refine Eventually.of_forall fun m t => ?_
  change ∃ B, L.screen s m (List.ofFn t) = coalitionBits B ∧ ¬ L.H m B
  obtain ⟨B,hB⟩ := coalition_exists m (proposal s m (List.ofFn t)) (augment_length ..)
  unfold screen
  dsimp only
  rw [hB]
  split
  · refine ⟨∅,?_,L.empty m⟩
    unfold coalitionBits
    apply List.ext_getElem (by simp)
    intro i hi hi'
    simp
  · next h => exact ⟨B,rfl,fun h' => h ((L.decide_correct _ _).mpr h')⟩

lemma adapt_agrees (s : Sampler) (p : Param) {x : Word}
    (hx : ∃ A : Finset (Fin p.2), s.run p x = coalitionBits A ∧ ¬G p.2 A) :
    (L.adapt s).run (index p) x = augment (index p) p.2 (s.run p x) := by
  obtain ⟨A,hA,hn⟩ := hx
  obtain ⟨B,hB,he⟩ := L.indexed p A
  have hf : L.decideSet (index p,coalitionBits B) ≠ true :=
    fun h => hn (he.mp ((L.decide_correct _ _).mp h))
  simp only [adapt,screen,proposal,decode_index,count_index,hA,← hB,ite_eq_right hf]

end SSOWF.Grid.Lift
