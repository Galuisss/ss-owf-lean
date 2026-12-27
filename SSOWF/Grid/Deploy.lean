import SSOWF.Grid.Choice
import SSOWF.Grid.Transcript

/-! The extra private words at the paired length are published as part of the
public word. This transformation commutes with the two sampled views. -/

noncomputable section
namespace SSOWF.Grid
open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM Filter

def deploy (d : SSOWF.Dealer) : Dealer where
  coins p := d.coins (index p)
  share p b r := shrink p.2 (d.share (index p) b r)
  coins_time := d.coins_time.comp index_time
  share_time := by
    have := d.share_time
    have := shrink_time
    realize_ppt
  length p b r h := by
    exact List.length_take_of_le ((lt_index p).le.trans_eq (d.length _ _ _ h).symm)

def fields := Decoder.bits.pair Decoder.bits

def reconstruct (R : Distinguisher) (q : Param × Word) :=
  let a := fields.decode q.2
  R (index q.1) (packBits (augment (index q.1) q.1.2 a.1) (expand a.2))

lemma fields_pack (x y : Word) : fields.decode (packBits x y) = (x,y) :=
  fields.decode_enc _

lemma reconstruct_time {R : Distinguisher} (h : IsPPT encBool R) :
    IsPPTOn (encProd encParam encBits) encBool (reconstruct R) := by
  have := fields.computableInPolyTime
  have := augment_time
  have := expand_time
  realize_ppt [reconstruct,packBits]

variable {G : AccessFamily} (L : Lift G) (d : SSOWF.Dealer)

theorem deploy_correct (hc : d.Correct L.H) : (deploy d).Correct G := by
  obtain ⟨R,hR,ε,he,hrec⟩ := hc
  refine ⟨reconstruct R,reconstruct_time hR,fun N _ =>
    ⟨fun k => ε (index (k,N k)),negligible_index he N,?_⟩⟩
  filter_upwards [(grows N).eventually hrec] with k hk
  intro A hA b
  let p := (k,N k)
  obtain ⟨B,hB,heq⟩ := L.indexed p A
  refine le_trans (le_of_eq ?_) (hk B (heq.mpr hA) b)
  apply avg_congr
  intro r
  have hl := d.length (index p) b (List.ofFn r) List.length_ofFn
  change (ProbComp.eval (reconstruct R (p,packBits (coalitionBits A)
    (showTo p.2 (coalitionBits A) (shrink p.2 (d.share (index p) b (List.ofFn r)))))) (!b)).toReal =
      (ProbComp.eval (R (index p) (packBits (coalitionBits B)
        (showTo (index p) (coalitionBits B) (d.share (index p) b (List.ofFn r))))) (!b)).toReal
  simp only [reconstruct,fields_pack,hB,expand_show (lt_index p).le _ _ hl]

def convertView (n : ℕ) (z : Word) :=
  let q := fields.decode z
  packBits q.1 (compact n q.2)

lemma convert_time :
    ComputableInPolyTime (fun p : ℕ × Word => convertView p.1 p.2)
      (encProd encUnary encBits) encBits := by
  have := fields.computableInPolyTime
  have := compact_time
  realize_ppt [convertView,packBits]

lemma deploy_ensemble (s : Sampler) (b : Bool) (p : Param)
    (hs : ∀ t : Secrets.Bits (s.size p), ∃ A : Finset (Fin p.2),
      s.run p (List.ofFn t) = coalitionBits A ∧ ¬G p.2 A) :
    (d.ensemble (L.adapt s) b (index p)).map (convertView p.2) =
      (deploy d).ensemble s b p := by
  rw [SSOWF.Dealer.ensemble, Dealer.ensemble, PMF.map_bind]
  have hm : (L.adapt s).size (index p) = s.size p := by simp only [Lift.adapt,decode_index]
  rw [hm]
  apply PMF.bind_congr_on_support
  intro state hstate
  have ha := hs (BitString.ofList (s.size p) state)
  rw [BitString.ofFn_ofList (BitString.length_of_mem_support_uniformList hstate)] at ha
  rw [PMF.map_comp]
  apply PMF.map_congr_on_support
  intro r hr
  have hl := d.length (index p) b r (BitString.length_of_mem_support_uniformList hr)
  simp only [Function.comp_apply, convertView, fields_pack, L.adapt_agrees s p ha,
    compact_show (lt_index p).le _ _ hl, deploy]

end SSOWF.Grid
