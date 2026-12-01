import OMAStatements.S_arxiv_2303_09708

open OMA.S_arxiv_2303_09708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _
  have h2 : A n * (C * R) = C * R * A n := by
    apply Subtype.ext
    show !![(1 : ℝ), 1 + 2 * Real.cos (Real.pi / n); 0, 1] * (!![-1, 1; -1, 0] * !![0, -1; 1, 0]) =
      (!![-1, 1; -1, 0] * !![0, -1; 1, 0]) * !![(1 : ℝ), 1 + 2 * Real.cos (Real.pi / n); 0, 1]
    simp
    ring
  refine ⟨h2, ?_⟩
  calc R * A n * R⁻¹ = C⁻¹ * (C * R * A n) * R⁻¹ := by group
    _ = C⁻¹ * (A n * (C * R)) * R⁻¹ := by rw [h2]
    _ = C⁻¹ * A n * C := by group
