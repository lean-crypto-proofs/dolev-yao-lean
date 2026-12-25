/-
Copyright (c) 2026 Rodrigo Nogueira. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rodrigo Nogueira
-/
module

public import DolevYao1983.Theorem1

/-!
# Examples

Example 1 of the paper, broken by an explicit attack and by `theorem1`, and a secure protocol.
-/

@[expose] public section

namespace DolevYao1983.Examples

open DolevYao1983 Protocol

variable {U : Type*}

/-- Example 1 of the paper: `X` sends `E_Y M`, `Y` replies `E_X D_Y E_Y M`. -/
def example1 : Protocol where
  α := [[.encY]]
  β := [[.encX, .decY]]
  α_pos := by simp
  β_length := by simp
  α_mem := by simp
  β_mem := by simp
  α_reduced := by simp
  β_reduced := by simp [Sym.cancels]

theorem example1_messages (x y : U) :
    example1.N x y 0 (by decide) = [E y] ∧ example1.N x y 1 (by decide) = [E x, D y, E y] :=
  ⟨rfl, rfl⟩

/-- The attack of the paper's Section I: `Z` intercepts `E_Y M`, sends it to `Y` under its own
name, gets back `E_Z D_Y E_Y M = E_Z M`, and applies `D_Z`. -/
theorem example1_attack (x y z : U) (hzy : z ≠ y) : ¬ example1.Secure x y z := by
  refine not_not.2 ⟨[D z] ++ [E z, D y], ?_, 0, by decide, ?_⟩
  · refine append_mem_admissible (mem_admissible_of_gen (Or.inl (Or.inl (Or.inr rfl))))
      (mem_admissible_of_gen (Or.inr ⟨0, by decide, z, y, hzy, rfl⟩))
  · exact .head FreeGroup.Red.Step.cons_not (.head FreeGroup.Red.Step.cons_not .refl)

/-- `theorem1` agrees: the reply decrypts with `D_Y` but does not encrypt with `E_Y`. -/
theorem example1_not_secure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    ¬ example1.Secure x y z := by
  rw [theorem1 _ x y z hxy hzx hzy]
  rintro ⟨-, -, h⟩
  have := h 0 (by simp [example1])
  simp [Balancing, example1, word, Sym.inst, E, D, hxy.symm] at this

/-- `α₁ = E_Y`, `β₁ = E_Y E_X D_Y`: the reply decrypts with `D_Y`, but also encrypts with `E_Y`. -/
def secureExample : Protocol where
  α := [[.encY]]
  β := [[.encY, .encX, .decY]]
  α_pos := by simp
  β_length := by simp
  α_mem := by simp
  β_mem := by simp
  α_reduced := by simp
  β_reduced := by simp [Sym.cancels]

theorem secureExample_secure (x y z : U) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) :
    secureExample.Secure x y z := by
  rw [theorem1 _ x y z hxy hzx hzy]
  refine ⟨Or.inr (by simp [secureExample, word, Sym.inst]), fun i hi h1 => ?_, fun i hi => ?_⟩
  · simp [secureExample] at hi; omega
  · have : i = 0 := by simpa [secureExample] using hi
    subst this
    intro _
    simp [secureExample, word, Sym.inst]

end DolevYao1983.Examples
