import OMAStatements.S_mo_157564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  refine ⟨(Summable.of_norm h).comp_injective σ.injective, ?_⟩
  exact Equiv.tsum_eq σ a
