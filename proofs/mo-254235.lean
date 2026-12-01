import OMAStatements.S_mo_254235

-- Proof of MathOverflow 254235 Part 2 against waiting PR 120093 (mod 9 = 6, verified faithful).
-- Take X(t) = [[cos t, sin t], [sin t, -cos t]] and Y(t) = [[-sin t, cos t], [cos t, sin t]],
-- a 2*pi-periodic orbit on the unit circle in the Pauli span of sigma_z and sigma_x.
-- Since X(t)^2 = (cos^2 t + sin^2 t) * I = I, we have X(t)^3 - X(t) = 0 identically,
-- so X' = Y = Y - (X^3 - X) and Y' = -X; and (X(t), Y(t)) is never both diagonal because
-- X(t) 0 1 = sin t and Y(t) 0 1 = cos t cannot both vanish.

namespace Mo254235Proof

noncomputable def X (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos t, Real.sin t; Real.sin t, -Real.cos t]

noncomputable def Y (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-Real.sin t, Real.cos t; Real.cos t, Real.sin t]

lemma X_sq (t : ℝ) : X t * X t = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  · simpa [sq] using Real.cos_sq_add_sin_sq t
  · ring
  · ring
  · simpa [sq] using Real.sin_sq_add_cos_sq t

lemma X_cube (t : ℝ) : X t ^ 3 = X t := by
  rw [pow_succ, pow_two, X_sq, one_mul]

lemma X_cube_sub (t : ℝ) : X t ^ 3 - X t = 0 := by
  rw [X_cube, sub_self]

lemma main_proof : ∃ (X Y : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (T : ℝ),
    0 < T ∧ Function.Periodic X T ∧ Function.Periodic Y T ∧
    (∃ s t, (X s, Y s) ≠ (X t, Y t)) ∧
    (∀ t i j,
      HasDerivAt (fun s => X s i j) ((Y t - (X t ^ 3 - X t)) i j) t ∧
      HasDerivAt (fun s => Y s i j) ((-X t) i j) t) ∧
    ∀ t, ¬ ((X t).IsDiag ∧ (Y t).IsDiag) := by
  refine ⟨X, Y, 2 * Real.pi, by positivity, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · intro t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Y, Real.cos_add_two_pi, Real.sin_add_two_pi]
  · refine ⟨0, Real.pi, ?_⟩
    intro h
    have h00 : Real.cos 0 = Real.cos Real.pi := congrArg (fun p => p.1 0 0) h
    norm_num at h00
  · intro t i j
    rw [X_cube_sub, sub_zero]
    fin_cases i <;> fin_cases j
    · refine ⟨?_, ?_⟩
      · simpa [X, Y] using Real.hasDerivAt_cos t
      · simpa [X, Y] using (Real.hasDerivAt_sin t).fun_neg
    · refine ⟨?_, ?_⟩
      · simpa [X, Y] using Real.hasDerivAt_sin t
      · simpa [X, Y] using Real.hasDerivAt_cos t
    · refine ⟨?_, ?_⟩
      · simpa [X, Y] using Real.hasDerivAt_sin t
      · simpa [X, Y] using Real.hasDerivAt_cos t
    · refine ⟨?_, ?_⟩
      · simpa [X, Y] using (Real.hasDerivAt_cos t).fun_neg
      · simpa [X, Y] using Real.hasDerivAt_sin t
  · intro t ⟨hXd, hYd⟩
    have h1 : X t 0 1 = 0 := hXd (show (0 : Fin 2) ≠ 1 by decide)
    have h2 : Y t 0 1 = 0 := hYd (show (0 : Fin 2) ≠ 1 by decide)
    simp [X, Y] at h1 h2
    have hsq := Real.sin_sq_add_cos_sq t
    rw [h1, h2] at hsq
    norm_num at hsq

end Mo254235Proof

theorem OMA.solution : type_of% @OMA.S_mo_254235.main := Mo254235Proof.main_proof
