import SSOWF

#check SSOWF.R1
#check SSOWF.Grid.css_mP_iff_owf
#check SSOWF.Grid.css_monotoneP_implies_owf
#check SSOWF.Grid.linear_witness
#print axioms SSOWF.R1
#print axioms SSOWF.Grid.theorem_one
#print axioms SSOWF.Grid.css_mP_implies_owf
#print axioms SSOWF.Grid.css_monotoneP_implies_owf
#print axioms SSOWF.Grid.css_mP_iff_owf
#print axioms SSOWF.Grid.css_binary_iff_owf
#print axioms SSOWF.Grid.nonuniform_mP_iff_owf
#print axioms SSOWF.Grid.nonuniform_binary_iff_owf
#print axioms SSOWF.Grid.nonuniform_monotoneP_implies_owf
#print axioms SSOWF.Grid.linear_witness
#print axioms SSOWF.Grid.Dealer.static_of_fixed
#print axioms SSOWF.Grid.Dealer.fixed_of_static
#print axioms SSOWF.Grid.deploy_fixed
#print axioms SSOWF.Yao.Network.fixed_privacy
#print axioms SSOWF.binary_iff_mp
#print axioms SSOWF.Lowering.compile_time
#print axioms SSOWF.Lowering.compile_eval
#print axioms SSOWF.css_binary_iff_owf
#print axioms SSOWF.advice_css_binary_iff_owf
#check SSOWF.main_result
#check SSOWF.single_sampler
#check SSOWF.linear_fixed_advice
#check SSOWF.css_mP_implies_owf
#check SSOWF.css_monotoneP_implies_owf

#print axioms SSOWF.main_result
#print axioms SSOWF.theorem_one
#print axioms SSOWF.witness_proper
#print axioms SSOWF.single_sampler
#print axioms SSOWF.witness_implies_owf
#print axioms SSOWF.css_mP_implies_owf
#print axioms SSOWF.css_monotoneP_implies_owf
#print axioms SSOWF.witness_advice_implies_owf
#print axioms SSOWF.advice_css_mP_implies_owf
#print axioms SSOWF.advice_css_monotoneP_implies_owf
#print axioms SSOWF.linear_size
#print axioms SSOWF.linear_single_sampler
#print axioms SSOWF.linear_fixed_advice
#print axioms SSOWF.linear_necessity
#print axioms SSOWF.linear_advice_necessity
#print axioms SSOWF.Separator.gate_bound
#print axioms SSOWF.Linear.gate_bound
#print axioms SSOWF.samplePos_polyTime
#print axioms SSOWF.sampleNeg_polyTime
#print axioms SSOWF.Prediction.oneWay
#print axioms SSOWF.PrefixHash.reduction
#print axioms SSOWF.negative_error
#print axioms SSOWF.good_parameters
#print axioms Secrets.lemma_three
#check SSOWF.css_mP_iff_owf
#check SSOWF.advice_css_mP_iff_owf
#print axioms SSOWF.css_mP_iff_owf
#print axioms SSOWF.advice_css_mP_iff_owf
#print axioms SSOWF.owf_implies_css_mP
#print axioms SSOWF.advice_owf_implies_css_mP
#print axioms SSOWF.Yao.Network.correct
#print axioms SSOWF.Yao.Network.privacy
#print axioms SSOWF.Yao.Network.advice_privacy
#print axioms SSOWF.Yao.ofMP
#print axioms Cslib.Crypto.OneWay.exists_pseudorandomGenerator
#check SSOWF.theorem_one_full
#print axioms SSOWF.theorem_one_full
#print axioms SSOWF.css_binary_implies_owf
#print axioms SSOWF.advice_css_binary_implies_owf
#print axioms SSOWF.Shallow.signedWitness
#print axioms SSOWF.Shallow.uniform_shallow
#print axioms SSOWF.Shallow.core_eq
#print axioms SSOWF.Binary.compile_time
#print axioms SSOWF.Binary.compile_eval
#print axioms SSOWF.Binary.gate_bound
#print axioms SSOWF.Binary.depth_bound
#print axioms SSOWF.explicit_depth
#print axioms SSOWF.shallow_equivalences

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`SSOWF).isPrefixOf mod do continue
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      if ci.isUnsafe || ci.isPartial then continue
      total := total + 1
      for a in ← collectAxioms ci.name do
        unless allowed.contains a do
          throwError "unexpected axiom {a} in {ci.name}"
  if total = 0 then throwError "missing SSOWF declarations"
  logInfo m!"Axiom audit passed for {total} safe declarations in {modules} project modules."
