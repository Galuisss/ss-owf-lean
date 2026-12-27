import SSOWF.Grid.Embedded
import SSOWF.Yao.Fixed

/-! The two-parameter statements. The nonuniform version permits arbitrary choices
of forbidden coalitions and polynomial-length state, made before the dealer runs. -/

namespace SSOWF
open Cslib Cslib.Crypto Turing.MultiTapeTM Filter

namespace Grid

def NonuniformSharing (G : AccessFamily) : Prop :=
  ∃ d : Dealer, d.Correct G ∧ d.StaticPrivate G

def NonuniformCSS (C : AccessFamily → Prop) : Prop := ∀ G, C G → NonuniformSharing G

theorem of_nonuniform {G : AccessFamily} (c : Padded G) (h : NonuniformSharing G) :
    AdviceOWF := by
  obtain ⟨d,hc,hp⟩ := h
  exact c.fixed_necessity d.diagonal (d.diagonal.correct_decodes (d.correct_diagonal hc))
    (d.fixed_diagonal (d.fixed_of_static hp))

theorem of_advised_owf (h : AdviceOWF) : NonuniformCSS IsMP := by
  intro G hG
  obtain ⟨L⟩ := ofMP hG
  obtain ⟨W⟩ := Yao.ofMP L.mp
  obtain ⟨_,hF,_⟩ := h
  obtain ⟨_,hgen⟩ := hF.exists_nonuniformPRG
  have hg := hgen.amplify W.stretch W.stretch_time W.expands
  let d := W.dealer _ (W.shorten_time hg.polyTime)
  have hc : d.Correct L.H := W.correct _ _
  have hp : d.FixedPrivate L.H := W.fixed_privacy hg
  exact ⟨deploy d,deploy_correct L d hc,(deploy d).static_of_fixed (deploy_fixed L d hp)⟩

theorem nonuniform_mP_iff_owf : NonuniformCSS IsMP ↔ AdviceOWF :=
  ⟨fun h => of_nonuniform signedWitness (h _ witness_isMP),of_advised_owf⟩

theorem nonuniform_binary_iff_owf : NonuniformCSS IsBinaryMP ↔ AdviceOWF :=
  ⟨fun h => of_nonuniform signedWitness (h _ (mp_binary witness_isMP)),
    fun h _ hg => of_advised_owf h _ (binary_mp hg)⟩

theorem nonuniform_monotoneP_implies_owf (h : NonuniformCSS IsMonotoneP) : AdviceOWF :=
  of_nonuniform signedWitness (h _ (mp_sub_monoP witness_isMP))

theorem linear_witness :
    IsMP Linear.witness ∧ IsBinaryMP Linear.witness ∧ LinearSize Linear.witness ∧
    (Sharing Linear.witness ↔ OWF) ∧ (NonuniformSharing Linear.witness ↔ AdviceOWF) :=
  ⟨Linear.witness_isMP,mp_binary Linear.witness_isMP,linear_size,
    ⟨fun h => linear_necessity (diagonal h),
      fun h => owf_implies_css_mP h _ Linear.witness_isMP⟩,
    ⟨of_nonuniform Linear.signedWitness,fun h => of_advised_owf h _ Linear.witness_isMP⟩⟩

end Grid

/-- Main theorem. The gate and depth guarantees hold for the same family
in both security models. The honest algorithms are uniform throughout. -/
theorem R1 :
    (Grid.CSS IsMP ↔ OWF) ∧ (Grid.CSS IsMonotoneP → OWF) ∧
    (Grid.NonuniformCSS IsMP ↔ AdviceOWF) ∧
    (Grid.NonuniformCSS IsMonotoneP → AdviceOWF) ∧
    ∀ g : ℕ → ℕ, ComputableInPolyTime g encUnary encNat → Tendsto g atTop atTop →
      ∃ G : AccessFamily, IsMP G ∧ IsBinaryMP G ∧ DepthBounds G g ∧
        (Grid.Sharing G ↔ OWF) ∧ (Grid.NonuniformSharing G ↔ AdviceOWF) := by
  refine ⟨Grid.css_mP_iff_owf,Grid.css_monotoneP_implies_owf,Grid.nonuniform_mP_iff_owf,
    Grid.nonuniform_monotoneP_implies_owf,fun g hg ht => ?_⟩
  exact ⟨Shallow.witness g,Shallow.witness_isMP hg,mp_binary (Shallow.witness_isMP hg),
    explicit_depth hg,(Grid.shallow hg ht).1,Grid.of_nonuniform (Shallow.signedWitness hg ht),
    fun h => Grid.of_advised_owf h _ (Shallow.witness_isMP hg)⟩

end SSOWF
