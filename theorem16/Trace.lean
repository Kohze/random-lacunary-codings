import IntegralConvergence
import IntegralDivergence
open Lean Elab Command

private partial def collectLocal (env : Environment) (n : Name)
    (seen : NameSet) : NameSet := Id.run do
  if seen.contains n then return seen
  if !(`Lacunary).isPrefixOf n && !n.toString.contains "Lacunary." then return seen
  let mut out := seen.insert n
  let some ci := env.find? n | return out
  let some body := ci.value? true | return out
  for child in body.getUsedConstants do
    out := collectLocal env child out
  return out

run_cmd do
  let env ← getEnv
  for root in [``Lacunary.integral_convergence_branch, ``Lacunary.integral_divergence_branch] do
    for n in (collectLocal env root {}).toList do
      if let some (.thmInfo _) := env.find? n then
        logInfo m!"EDGE {root} {n}"
