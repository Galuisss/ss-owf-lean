import SSOWF.Result
import SSOWF.Lowering.Uniform

/-! Every P-uniform family in the binary tree syntax has a P-uniform layered
monotone rule implementation. -/

namespace SSOWF

theorem binary_mp {G : AccessFamily} (h : IsBinaryMP G) : IsMP G := by
  obtain ⟨gen,ht,he⟩ := h
  refine ⟨fun n => Lowering.compile (gen n),Lowering.compile_time.comp ht,?_⟩
  intro n A
  rw [Lowering.compile_eval,he]

end SSOWF
