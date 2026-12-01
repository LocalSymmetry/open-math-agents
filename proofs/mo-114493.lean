import OMAStatements.S_mo_114493

-- Disproof against a statement another account has sent (pull request 119657); not merged yet.
-- Without a uniform lower bound the claim fails already for one function: f = 1 - z_0 has no
-- zero on the open polydisc, but its inverse is unbounded there.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  have hcoord : ∀ z : Fin 2 → ℂ, ‖z 0‖ ≤ ‖z‖ := fun z => norm_le_pi_norm z 0
  obtain ⟨g, hg, hsum⟩ := h 2 le_rfl 1 (fun _ z => 1 - z 0) (by
    intro i
    refine ⟨?_, 2, ?_⟩
    · exact ((differentiable_const _).sub (differentiable_apply 0)).differentiableOn
    · intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      calc ‖1 - z 0‖ ≤ ‖(1 : ℂ)‖ + ‖z 0‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith [hcoord z]) (by
    intro z hz
    refine ⟨0, ?_⟩
    rw [Metric.mem_ball, dist_zero_right] at hz
    intro h0
    have : z 0 = 1 := by linear_combination -h0
    have h1 := hcoord z
    rw [this, norm_one] at h1
    linarith)
  obtain ⟨_, M, hM⟩ := hg 0
  set t : ℝ := 1 - 1 / (|M| + 2) with ht
  have hpos : (0 : ℝ) < |M| + 2 := by positivity
  have ht1 : t < 1 := by
    have : 0 < 1 / (|M| + 2) := by positivity
    linarith
  have ht0 : 0 ≤ t := by
    have : 1 / (|M| + 2) ≤ 1 := by
      rw [div_le_one hpos]; linarith [abs_nonneg M]
    linarith
  let z : Fin 2 → ℂ := fun _ => (t : ℂ)
  have hz : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    show ‖fun _ : Fin 2 => (t : ℂ)‖ < 1
    rw [pi_norm_const, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact ht1
  have hs := hsum z hz
  simp only [Fin.sum_univ_one] at hs
  have h1t : (1 : ℂ) - (t : ℂ) = ((1 / (|M| + 2) : ℝ) : ℂ) := by
    rw [ht]; push_cast; ring
  have hgz : g 0 z = ((|M| + 2 : ℝ) : ℂ) := by
    have hz0 : z 0 = (t : ℂ) := rfl
    rw [hz0, h1t] at hs
    calc g 0 z = ((|M| + 2 : ℝ) : ℂ) * ((1 / (|M| + 2) : ℝ) : ℂ) * g 0 z := by
          rw [← Complex.ofReal_mul, mul_one_div_cancel hpos.ne', Complex.ofReal_one, one_mul]
      _ = ((|M| + 2 : ℝ) : ℂ) := by rw [mul_assoc, hs, mul_one]
  have hb := hM z hz
  rw [hgz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at hb
  linarith [le_abs_self M]
