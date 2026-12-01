import OMAStatements.S_mo_25053

-- Disproof against a statement another account has sent (pull request 120233); not merged yet.
-- With a = b = 0 (so a - b = 0 is rational) the operator T is the identity, and T^n f = f
-- converges everywhere for every f.

open MeasureTheory Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_25053.main) := by
  intro h
  obtain ⟨f, _, hf⟩ := h 1 le_rfl 0 0 ⟨0, by simp⟩
  apply hf
  have hT : OMA.S_mo_25053.T 0 0 f = f := by
    funext x
    simp only [OMA.S_mo_25053.T, add_zero]
    ring
  have hit : ∀ n : ℕ, (OMA.S_mo_25053.T 0 0)^[n] f = f := fun n =>
    Function.iterate_fixed hT n
  refine Eventually.of_forall fun x => ⟨f x, ?_⟩
  simp only [hit]
  exact tendsto_const_nhds
