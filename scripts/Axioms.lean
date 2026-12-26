/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
import DolevYao1983
import Lean

/-! Fails if a declaration of the library depends on an axiom other than Lean's three standard
ones, for example through `sorry` or `native_decide`. -/

open Lean

#print axioms DolevYao1983.theorem1
#print axioms DolevYao1983.theorem2
#print axioms DolevYao1983.theorem6

run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut n : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`DolevYao1983).isPrefixOf env.header.moduleNames[i]! then
      for c in env.header.moduleData[i]!.constNames do
        n := n + 1
        let axs ← Elab.Command.liftCoreM (collectAxioms c)
        if axs.any (!allowed.contains ·) then bad := bad.push (c, axs)
  if n == 0 then throwError "no declaration was checked"
  unless bad.isEmpty do throwError "declarations with other axioms: {bad}"
  logInfo m!"{n} declarations checked"
