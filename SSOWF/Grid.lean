import SSOWF.Grid.Security
import SSOWF.Lowering

/-! The principal theorem with two independent public parameters. A family of party
counts can be any polynomially bounded function of the security parameter. -/

namespace SSOWF
open Turing.MultiTapeTM Filter

theorem binary_iff_mp {G : AccessFamily} : IsBinaryMP G ↔ IsMP G :=
  ⟨binary_mp,mp_binary⟩

theorem css_binary_iff_owf : CSS IsBinaryMP ↔ OWF :=
  ⟨css_binary_implies_owf,fun h _ hg => owf_implies_css_mP h _ (binary_mp hg)⟩

theorem advice_css_binary_iff_owf : AdviceCSS IsBinaryMP ↔ AdviceOWF :=
  ⟨advice_css_binary_implies_owf,fun h _ hg => advice_owf_implies_css_mP h _ (binary_mp hg)⟩

namespace Grid

theorem witness_implies_owf (h : Sharing witness) : OWF :=
  SSOWF.witness_implies_owf (diagonal h)

theorem witness_advice_implies_owf (h : AdviceSharing witness) : AdviceOWF :=
  SSOWF.witness_advice_implies_owf (diagonal_advice h)

theorem css_mP_implies_owf (h : CSS IsMP) : OWF :=
  witness_implies_owf (h witness witness_isMP)

theorem css_monotoneP_implies_owf (h : CSS IsMonotoneP) : OWF :=
  witness_implies_owf (h witness (mp_sub_monoP witness_isMP))

theorem advice_css_mP_implies_owf (h : AdviceCSS IsMP) : AdviceOWF :=
  witness_advice_implies_owf (h witness witness_isMP)

theorem advice_css_monotoneP_implies_owf (h : AdviceCSS IsMonotoneP) : AdviceOWF :=
  witness_advice_implies_owf (h witness (mp_sub_monoP witness_isMP))

theorem owf_implies_css_mP (h : OWF) : CSS IsMP := by
  intro G hg
  obtain ⟨L⟩ := ofMP hg
  exact deploy_uniform L (SSOWF.owf_implies_css_mP h _ L.mp)

theorem advice_owf_implies_css_mP (h : AdviceOWF) : AdviceCSS IsMP := by
  intro G hg
  obtain ⟨L⟩ := ofMP hg
  exact deploy_advice L (SSOWF.advice_owf_implies_css_mP h _ L.mp)

theorem css_mP_iff_owf : CSS IsMP ↔ OWF :=
  ⟨css_mP_implies_owf,owf_implies_css_mP⟩

theorem advice_css_mP_iff_owf : AdviceCSS IsMP ↔ AdviceOWF :=
  ⟨advice_css_mP_implies_owf,advice_owf_implies_css_mP⟩

theorem css_binary_iff_owf : CSS IsBinaryMP ↔ OWF :=
  ⟨fun h => witness_implies_owf (h _ (mp_binary witness_isMP)),
    fun h _ hg => owf_implies_css_mP h _ (binary_mp hg)⟩

theorem advice_css_binary_iff_owf : AdviceCSS IsBinaryMP ↔ AdviceOWF :=
  ⟨fun h => witness_advice_implies_owf (h _ (mp_binary witness_isMP)),
    fun h _ hg => advice_owf_implies_css_mP h _ (binary_mp hg)⟩

theorem shallow {g : ℕ → ℕ} (hg : ComputableInPolyTime g encUnary encNat)
    (hlim : Tendsto g atTop atTop) :
    (Sharing (Shallow.witness g) ↔ OWF) ∧ (AdviceSharing (Shallow.witness g) ↔ AdviceOWF) :=
  ⟨⟨fun h => (shallow_equivalences hg hlim).1.mp (diagonal h),
    fun h => owf_implies_css_mP h _ (Shallow.witness_isMP hg)⟩,
    ⟨fun h => (shallow_equivalences hg hlim).2.mp (diagonal_advice h),
    fun h => advice_owf_implies_css_mP h _ (Shallow.witness_isMP hg)⟩⟩

/-- Theorem 1. Uniform PPT, polynomial advice, and a single access structure family
for each prescribed diverging, polynomial-time computable depth allowance. -/
theorem theorem_one :
    (CSS IsMP ↔ OWF) ∧ (CSS IsMonotoneP → OWF) ∧
    (AdviceCSS IsMP ↔ AdviceOWF) ∧ (AdviceCSS IsMonotoneP → AdviceOWF) ∧
    ∀ g : ℕ → ℕ, ComputableInPolyTime g encUnary encNat → Tendsto g atTop atTop →
      ∃ G : AccessFamily, IsMP G ∧ IsBinaryMP G ∧ DepthBounds G g ∧
        (Sharing G ↔ OWF) ∧ (AdviceSharing G ↔ AdviceOWF) :=
  ⟨css_mP_iff_owf,css_monotoneP_implies_owf,advice_css_mP_iff_owf,
    advice_css_monotoneP_implies_owf,fun g hg hlim =>
      ⟨Shallow.witness g,Shallow.witness_isMP hg,mp_binary (Shallow.witness_isMP hg),
        explicit_depth hg,shallow hg hlim⟩⟩

end Grid
end SSOWF
