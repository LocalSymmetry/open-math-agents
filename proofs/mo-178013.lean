import OMAStatements.S_mo_178013

-- Disproof of MathOverflow 178013 against pending PR 119643 (verified faithful).
-- Take N = 2, M = 1, H = diag(I, 0) (skew-Hermitian), x_0 = (1, 0) (unit vector).
-- Any smooth curve gamma : R -> C^2 with ||gamma t|| = 1 has g(t) = ||gamma t||^2 = 1,
-- so g''(0) = 0. On the other hand, g''(0) = 2 * (||gamma'(0)||^2 + Re <gamma(0), gamma''(0)>).
-- Since gamma'(0) = H x_0 = (I, 0) has norm 1 and gamma''(0) = 0, this gives 0 = 2.

open scoped BigOperators

namespace Mo178013Proof

def H0 : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, 0]

noncomputable def x0 : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]

lemma H0_skew : H0.conjTranspose = -H0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [H0]

lemma x0_norm : ‖x0‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [x0, Fin.sum_univ_two]

noncomputable def reCoord (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
  Complex.reCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

noncomputable def imCoord (i : Fin 2) : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ :=
  Complex.imCLM.comp ((EuclideanSpace.proj i).restrictScalars ℝ)

lemma hasDerivAt_sq_comp_clm {γ : ℝ → EuclideanSpace ℂ (Fin 2)}
    (hγ : ContDiff ℝ ⊤ γ) (L : EuclideanSpace ℂ (Fin 2) →L[ℝ] ℝ) :
    (∀ t : ℝ, HasDerivAt (fun s => (L (γ s)) ^ 2) (2 * L (γ t) * L (deriv γ t)) t) ∧
    HasDerivAt (fun s => 2 * L (γ s) * L (deriv γ s))
      (2 * (L (deriv γ 0)) ^ 2 + 2 * L (γ 0) * L (iteratedDeriv 2 γ 0)) 0 := by
  have h2 : ContDiff ℝ 2 γ := hγ.of_le le_top
  have hdiff1 : Differentiable ℝ γ := h2.differentiable (by norm_num)
  have hdiff2 : Differentiable ℝ (deriv γ) := by
    have h := h2.differentiable_iteratedDeriv 1 (by norm_num)
    simpa [iteratedDeriv_one] using h
  have hL1 : ∀ t : ℝ, HasDerivAt (fun s => L (γ s)) (L (deriv γ t)) t := fun t =>
    L.hasFDerivAt.comp_hasDerivAt t (hdiff1 t).hasDerivAt
  have hL2 : HasDerivAt (fun s => L (deriv γ s)) (L (iteratedDeriv 2 γ 0)) 0 := by
    have h := L.hasFDerivAt.comp_hasDerivAt 0 (hdiff2 0).hasDerivAt
    rwa [show deriv (deriv γ) 0 = iteratedDeriv 2 γ 0 by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  refine ⟨fun t => ?_, ?_⟩
  · refine ((hasDerivAt_pow 2 (L (γ t))).comp t (hL1 t)).congr_deriv ?_
    norm_num
  · exact (((hL1 0).const_mul 2).mul hL2).congr_deriv (by ring)

end Mo178013Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_178013.main) := by
  intro hmain
  obtain ⟨γ, hγ_smooth, hγ_norm, hγ_le, hγ_gt⟩ :=
    hmain 2 1 (by norm_num) (by norm_num)
      Mo178013Proof.H0 Mo178013Proof.H0_skew Mo178013Proof.x0 Mo178013Proof.x0_norm
  let g : ℝ → ℝ := fun t =>
    (Mo178013Proof.reCoord 0 (γ t)) ^ 2 + (Mo178013Proof.imCoord 0 (γ t)) ^ 2 +
    (Mo178013Proof.reCoord 1 (γ t)) ^ 2 + (Mo178013Proof.imCoord 1 (γ t)) ^ 2
  have hg_one : g = fun _ => (1 : ℝ) := by
    ext t
    have hn := hγ_norm t
    have hsq : ‖γ t‖ ^ 2 = 1 := by rw [hn]; norm_num
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hsq
    have hcsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hcsq, hcsq] at hsq
    simpa [g, Mo178013Proof.reCoord, Mo178013Proof.imCoord, add_assoc] using hsq
  obtain ⟨hr0_1, hr0_2⟩ := Mo178013Proof.hasDerivAt_sq_comp_clm hγ_smooth (Mo178013Proof.reCoord 0)
  obtain ⟨hi0_1, hi0_2⟩ := Mo178013Proof.hasDerivAt_sq_comp_clm hγ_smooth (Mo178013Proof.imCoord 0)
  obtain ⟨hr1_1, hr1_2⟩ := Mo178013Proof.hasDerivAt_sq_comp_clm hγ_smooth (Mo178013Proof.reCoord 1)
  obtain ⟨hi1_1, hi1_2⟩ := Mo178013Proof.hasDerivAt_sq_comp_clm hγ_smooth (Mo178013Proof.imCoord 1)
  let g' : ℝ → ℝ := fun t =>
    2 * Mo178013Proof.reCoord 0 (γ t) * Mo178013Proof.reCoord 0 (deriv γ t) +
    2 * Mo178013Proof.imCoord 0 (γ t) * Mo178013Proof.imCoord 0 (deriv γ t) +
    2 * Mo178013Proof.reCoord 1 (γ t) * Mo178013Proof.reCoord 1 (deriv γ t) +
    2 * Mo178013Proof.imCoord 1 (γ t) * Mo178013Proof.imCoord 1 (deriv γ t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t =>
    (((hr0_1 t).add (hi0_1 t)).add (hr1_1 t)).add (hi1_1 t)
  have hg'_zero : g' = fun _ => (0 : ℝ) := by
    ext t
    have h1 := (hg_deriv t).deriv
    rw [hg_one, deriv_const] at h1
    exact h1.symm
  have hg''_0 : deriv g' 0 =
      2 * (Mo178013Proof.reCoord 0 (deriv γ 0)) ^ 2 +
        2 * Mo178013Proof.reCoord 0 (γ 0) * Mo178013Proof.reCoord 0 (iteratedDeriv 2 γ 0) +
      (2 * (Mo178013Proof.imCoord 0 (deriv γ 0)) ^ 2 +
        2 * Mo178013Proof.imCoord 0 (γ 0) * Mo178013Proof.imCoord 0 (iteratedDeriv 2 γ 0)) +
      (2 * (Mo178013Proof.reCoord 1 (deriv γ 0)) ^ 2 +
        2 * Mo178013Proof.reCoord 1 (γ 0) * Mo178013Proof.reCoord 1 (iteratedDeriv 2 γ 0)) +
      (2 * (Mo178013Proof.imCoord 1 (deriv γ 0)) ^ 2 +
        2 * Mo178013Proof.imCoord 1 (γ 0) * Mo178013Proof.imCoord 1 (iteratedDeriv 2 γ 0)) :=
    (((hr0_2.add hi0_2).add hr1_2).add hi1_2).deriv
  rw [hg'_zero, deriv_const] at hg''_0
  have hd2 : iteratedDeriv 2 γ 0 = 0 := hγ_gt 2 (by norm_num)
  have hd1 : deriv γ 0 = WithLp.toLp 2 ((Mo178013Proof.H0 ^ 1).mulVec Mo178013Proof.x0.ofLp) := by
    rw [← iteratedDeriv_one]
    exact hγ_le 1 (by norm_num)
  rw [hd2, hd1] at hg''_0
  simp [Mo178013Proof.reCoord, Mo178013Proof.imCoord, Mo178013Proof.H0, Mo178013Proof.x0] at hg''_0
