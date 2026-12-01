import OMAStatements.S_mo_392003

-- Proof of MathOverflow 392003 against waiting PR 130155 (mod 9 = 6, verified faithful).
-- At the left endpoint 0 (and at R by reflection t |-> R - t):
-- 1. From theta(t) / t^a -> 1, choose delta in (0, min (R/2) 1) with (1/2) t^a <= theta(t) <= 2 t^a.
-- 2. MemLp y 2 (weightedMeasure R theta) gives IntegrableOn (theta * y^2) (Ioo 0 R) volume, hence
--    IntegrableOn (theta * y) (Ioo 0 delta) volume via |y| <= 1 + y^2.
-- 3. FTC + dominated convergence with theta * y' -> 0 gives
--    theta(t) * deriv y t = -lambda * integral_0^t theta(s) * y(s) ds for t in (0, delta].
-- 4. AM-GM with c = t^(-(a+1)/2) gives |deriv y t| <= C0 * t^((1-a)/2), yielding an initial
--    power bound |y t| <= M0 * t^(-beta0) with 0 <= beta0 < a.
-- 5. Finite induction drops beta by 3/2 per step (avoiding exponent -1) until y is bounded on (0, delta].
-- 6. One final pass gives |deriv y t| <= C * t on (0, delta], whence y has limit L0 at 0+ with
--    |y t - L0| <= C * t^2, giving HasDerivWithinAt Y 0 (Icc 0 R) 0.

open Filter Topology MeasureTheory Set
open scoped ContDiff

namespace Mo392003Proof

open OMA.S_mo_392003

lemma integrableOn_theta_mul_sq {R : ℝ} {θ y : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Ioo 0 R))
    (hθ_pos : ∀ t ∈ Ioo 0 R, 0 < θ t)
    (hy_cont : ContinuousOn y (Ioo 0 R))
    (hy_lp : MemLp y 2 (weightedMeasure R θ)) :
    IntegrableOn (fun t => θ t * (y t) ^ 2) (Ioo 0 R) volume := by
  have hmeas_θ : AEMeasurable (fun t => ENNReal.ofReal (θ t)) (volume.restrict (Ioo 0 R)) :=
    (ENNReal.continuous_ofReal.comp_continuousOn hθ_cont).aemeasurable isOpen_Ioo.measurableSet
  have hmeas_y2 : AEMeasurable (fun t => ‖(y t) ^ 2‖ₑ) (volume.restrict (Ioo 0 R)) :=
    (continuous_enorm.comp_continuousOn (hy_cont.pow 2)).aemeasurable isOpen_Ioo.measurableSet
  have hsq_int : Integrable (fun t => (y t) ^ 2) (weightedMeasure R θ) := hy_lp.integrable_sq
  have hfin : ∫⁻ t, ‖(y t) ^ 2‖ₑ ∂(weightedMeasure R θ) < ⊤ := hsq_int.hasFiniteIntegral
  rw [weightedMeasure, lintegral_withDensity_eq_lintegral_mul₀ hmeas_θ hmeas_y2] at hfin
  simp only [Pi.mul_apply] at hfin
  have haesm : AEStronglyMeasurable (fun t => θ t * (y t) ^ 2) (volume.restrict (Ioo 0 R)) :=
    (hθ_cont.mul (hy_cont.pow 2)).aestronglyMeasurable isOpen_Ioo.measurableSet
  refine ⟨haesm, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (∫⁻ t in Ioo 0 R, ‖θ t * (y t) ^ 2‖ₑ) =
      ∫⁻ t in Ioo 0 R, ENNReal.ofReal (θ t) * ‖(y t) ^ 2‖ₑ := by
    refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun t ht => ?_
    have hpos : 0 ≤ θ t := (hθ_pos t ht).le
    have hsq_nn : 0 ≤ (y t) ^ 2 := sq_nonneg (y t)
    rw [Real.enorm_eq_ofReal (mul_nonneg hpos hsq_nn), Real.enorm_eq_ofReal hsq_nn,
      ENNReal.ofReal_mul hpos]
  rw [heq]
  exact hfin

lemma exists_left_window {R a : ℝ} (hR : 0 < R) {θ : ℝ → ℝ}
    (htend : Tendsto (fun t => θ t / t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < R / 2 ∧ δ < 1 ∧
      ∀ t ∈ Ioc 0 δ, (1 / 2 : ℝ) * t ^ a ≤ θ t ∧ θ t ≤ 2 * t ^ a := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), |θ t / t ^ a - 1| < 1 / 2 := by
    have h1 := (Metric.tendsto_nhds.mp htend) (1 / 2) (by norm_num)
    simpa [Real.dist_eq] using h1
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let δ := min (ε / 2) (min (R / 4) (1 / 2))
  have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hδ_lt_ε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_lt_R2 : δ < R / 2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδ_lt_1 : δ < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  refine ⟨δ, hδ_pos, hδ_lt_R2, hδ_lt_1, fun t ht => ?_⟩
  have hmem : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]
    exact lt_of_le_of_lt ht.2 hδ_lt_ε
  have habs : |θ t / t ^ a - 1| < 1 / 2 := hball ⟨hmem, ht.1⟩
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  have hlow : (1 / 2 : ℝ) < θ t / t ^ a := by linarith [(abs_lt.mp habs).1]
  have hhigh : θ t / t ^ a < 2 := by linarith [(abs_lt.mp habs).2]
  constructor
  · have := (lt_div_iff₀ hta).mp hlow
    linarith
  · have := (div_lt_iff₀ hta).mp hhigh
    linarith

lemma flux_integral_formula {R a δ : ℝ} (hR : 0 < R) (ha : 0 < a) (hδ : 0 < δ)
    (hδR : δ < R / 2) (hδ1 : δ < 1)
    {θ y : ℝ → ℝ} {ev : ℝ}
    (hθ_smooth : ContDiffOn ℝ ∞ θ (Ioo 0 R))
    (hθ_pos : ∀ t ∈ Ioo 0 R, 0 < θ t)
    (hθ_win : ∀ t ∈ Ioc 0 δ, (1 / 2 : ℝ) * t ^ a ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hy_c2 : ContDiffOn ℝ 2 y (Ioo 0 R))
    (hy_sq_int : IntegrableOn (fun t => θ t * (y t) ^ 2) (Ioo 0 R) volume)
    (hode : ∀ t ∈ Ioo 0 R, deriv (fun s => θ s * deriv y s) t + ev * θ t * y t = 0)
    (hflux : Tendsto (fun t => θ t * deriv y t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    IntegrableOn (fun t => θ t * |y t|) (Ioc 0 δ) volume ∧
      ∀ t ∈ Ioc 0 δ, θ t * deriv y t = -ev * ∫ s in (0 : ℝ)..t, θ s * y s := by
  have hsub : Ioc 0 δ ⊆ Ioo 0 R := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hθ_cont : ContinuousOn θ (Ioo 0 R) := hθ_smooth.continuousOn
  have hy_cont : ContinuousOn y (Ioo 0 R) := hy_c2.continuousOn
  have hθ_int_δ : IntegrableOn θ (Ioc 0 δ) volume := by
    have hconst : IntegrableOn (fun _ : ℝ => (2 : ℝ)) (Ioc 0 δ) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    refine hconst.mono' ((hθ_cont.mono hsub).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (hθ_pos s (hsub hs)).le]
    have hle1 : s ^ a ≤ 1 := Real.rpow_le_one hs.1.le (by linarith [hs.2]) ha.le
    linarith [(hθ_win s hs).2]
  have hysq_int_δ : IntegrableOn (fun s => θ s * (y s) ^ 2) (Ioc 0 δ) volume :=
    hy_sq_int.mono_set hsub
  have hdom : IntegrableOn (fun s => θ s + θ s * (y s) ^ 2) (Ioc 0 δ) volume :=
    hθ_int_δ.add hysq_int_δ
  have habs_int : IntegrableOn (fun s => θ s * |y s|) (Ioc 0 δ) volume := by
    refine hdom.mono'
      (((hθ_cont.mono hsub).mul (hy_cont.mono hsub).abs).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hpos : 0 ≤ θ s := (hθ_pos s (hsub hs)).le
    rw [Real.norm_of_nonneg (mul_nonneg hpos (abs_nonneg _))]
    have h1 : |y s| ≤ 1 + (y s) ^ 2 := by
      have : (|y s| - 1) ^ 2 ≥ 0 := sq_nonneg _
      have hsq : |y s| ^ 2 = (y s) ^ 2 := sq_abs (y s)
      nlinarith
    nlinarith
  have hy_int : IntegrableOn (fun s => θ s * y s) (Ioc 0 δ) volume := by
    refine habs_int.mono'
      (((hθ_cont.mono hsub).mul (hy_cont.mono hsub)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hθ_pos s (hsub hs)).le]
  refine ⟨habs_int, fun t ht => ?_⟩
  have hθ_diff : DifferentiableOn ℝ θ (Ioo 0 R) := hθ_smooth.differentiableOn (by simp)
  have hy'_c1 : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) :=
    hy_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hy'_diff : DifferentiableOn ℝ (deriv y) (Ioo 0 R) :=
    hy'_c1.differentiableOn (by norm_num)
  have hftc : ∀ ε ∈ Ioo 0 t,
      θ t * deriv y t - θ ε * deriv y ε = -ev * ∫ s in ε..t, θ s * y s := by
    intro ε hε
    have hsub_εt : Icc ε t ⊆ Ioo 0 R := fun s hs => ⟨by linarith [hε.1, hs.1], by linarith [hs.2, ht.2]⟩
    have hderiv : ∀ s ∈ uIcc ε t,
        HasDerivAt (fun u => θ u * deriv y u) (-ev * (θ s * y s)) s := by
      intro s hs
      rw [Set.uIcc_of_le hε.2.le] at hs
      have hsO : s ∈ Ioo 0 R := hsub_εt hs
      have hd1 : DifferentiableAt ℝ (fun u => θ u * deriv y u) s :=
        (hθ_diff.differentiableAt (isOpen_Ioo.mem_nhds hsO)).mul
          (hy'_diff.differentiableAt (isOpen_Ioo.mem_nhds hsO))
      have hd2 : deriv (fun u => θ u * deriv y u) s = -ev * (θ s * y s) := by
        have := hode s hsO
        linarith
      rw [← hd2]
      exact hd1.hasDerivAt
    have hint : IntervalIntegrable (fun s => -ev * (θ s * y s)) volume ε t := by
      have hcont : ContinuousOn (fun s => -ev * (θ s * y s)) (uIcc ε t) := by
        rw [Set.uIcc_of_le hε.2.le]
        exact continuousOn_const.mul ((hθ_cont.mono hsub_εt).mul (hy_cont.mono hsub_εt))
      exact hcont.intervalIntegrable
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at h1
    exact h1.symm
  have hlim_lhs : Tendsto (fun ε => θ t * deriv y t - θ ε * deriv y ε) (𝓝[>] (0 : ℝ))
      (𝓝 (θ t * deriv y t)) := by
    simpa using tendsto_const_nhds.sub hflux
  have hlim_int : Tendsto (fun ε => ∫ s in ε..t, θ s * y s) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ s in (0 : ℝ)..t, θ s * y s)) := by
    have ht_sub : Ioc 0 t ⊆ Ioc 0 δ := Ioc_subset_Ioc_right ht.2
    have hy_int_t : IntegrableOn (fun s => θ s * y s) (Ioc 0 t) volume := hy_int.mono_set ht_sub
    have habs_int_t : IntegrableOn (fun s => θ s * |y s|) (Ioc 0 t) volume := habs_int.mono_set ht_sub
    have hlim_dom : Tendsto (fun ε : ℝ => ∫ s in Ioc 0 t, (Ioc ε t).indicator (fun u => θ u * y u) s)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ s in Ioc 0 t, θ s * y s)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun s => θ s * |y s|) ?_ ?_ habs_int_t ?_
      · refine Eventually.of_forall fun ε => ?_
        exact hy_int_t.aestronglyMeasurable.indicator measurableSet_Ioc
      · refine Eventually.of_forall fun ε => ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hmem : s ∈ Ioc ε t
        · rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (hθ_pos s (hsub (ht_sub hs))).le]
        · rw [Set.indicator_of_notMem hmem, norm_zero]
          exact mul_nonneg (hθ_pos s (hsub (ht_sub hs))).le (abs_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hev_s : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < s :=
          eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds hs.1)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev_s] with ε hε
        rw [Set.indicator_of_mem (show s ∈ Ioc ε t from ⟨hε, hs.2⟩)]
    rw [intervalIntegral.integral_of_le ht.1.le]
    refine hlim_dom.congr' ?_
    have hev_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo 0 t :=
      Ioo_mem_nhdsGT ht.1
    filter_upwards [hev_lt] with ε hε
    rw [intervalIntegral.integral_of_le hε.2.le]
    have hsub_ε : Ioc ε t ⊆ Ioc 0 t := Ioc_subset_Ioc_left hε.1.le
    rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub_ε]
  have hlim_rhs : Tendsto (fun ε => -ev * ∫ s in ε..t, θ s * y s) (𝓝[>] (0 : ℝ))
      (𝓝 (-ev * ∫ s in (0 : ℝ)..t, θ s * y s)) :=
    tendsto_const_nhds.mul hlim_int
  have heq_ev : (fun ε => θ t * deriv y t - θ ε * deriv y ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => -ev * ∫ s in ε..t, θ s * y s) := by
    filter_upwards [Ioo_mem_nhdsGT ht.1] with ε hε
    exact hftc ε hε
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' heq_ev.symm)

lemma abs_deriv_le_from_flux {a δ ev : ℝ} (hev : 0 ≤ ev)
    {θ y : ℝ → ℝ}
    (hθ_pos : ∀ t ∈ Ioc 0 δ, 0 < θ t)
    (hθ_win : ∀ t ∈ Ioc 0 δ, (1 / 2 : ℝ) * t ^ a ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (habs_int : IntegrableOn (fun t => θ t * |y t|) (Ioc 0 δ) volume)
    (hflux_eq : ∀ t ∈ Ioc 0 δ, θ t * deriv y t = -ev * ∫ s in (0 : ℝ)..t, θ s * y s)
    {t : ℝ} (ht : t ∈ Ioc 0 δ) :
    |deriv y t| ≤ 2 * ev * t ^ (-a) * ∫ s in (0 : ℝ)..t, θ s * |y s| := by
  have hta : 0 < t ^ a := Real.rpow_pos_of_pos ht.1 a
  have hθt : (1 / 2 : ℝ) * t ^ a ≤ θ t := (hθ_win t ht).1
  have hθt_pos : 0 < θ t := hθ_pos t ht
  have heq := hflux_eq t ht
  have habs_eq : θ t * |deriv y t| = ev * |∫ s in (0 : ℝ)..t, θ s * y s| := by
    have h1 := congrArg abs heq
    rw [abs_mul, abs_of_pos hθt_pos, abs_mul, abs_neg, abs_of_nonneg hev] at h1
    exact h1
  have hint_le : |∫ s in (0 : ℝ)..t, θ s * y s| ≤ ∫ s in (0 : ℝ)..t, θ s * |y s| := by
    have h1 := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (f := fun s => θ s * y s) ht.1.le
    refine h1.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    rw [abs_mul, abs_of_pos (hθ_pos s ⟨hs.1, hs.2.trans ht.2⟩)]
  have hmul_le : (1 / 2 : ℝ) * t ^ a * |deriv y t| ≤ ev * ∫ s in (0 : ℝ)..t, θ s * |y s| := by
    calc (1 / 2 : ℝ) * t ^ a * |deriv y t|
        ≤ θ t * |deriv y t| := mul_le_mul_of_nonneg_right hθt (abs_nonneg _)
      _ = ev * |∫ s in (0 : ℝ)..t, θ s * y s| := habs_eq
      _ ≤ ev * ∫ s in (0 : ℝ)..t, θ s * |y s| := mul_le_mul_of_nonneg_left hint_le hev
  have hinv : t ^ (-a) = (t ^ a)⁻¹ := Real.rpow_neg ht.1.le a
  rw [hinv]
  have h2 := mul_le_mul_of_nonneg_left hmul_le (show 0 ≤ 2 * (t ^ a)⁻¹ by positivity)
  have hlhs : 2 * (t ^ a)⁻¹ * ((1 / 2 : ℝ) * t ^ a * |deriv y t|) = |deriv y t| := by
    field_simp [hta.ne']
  rw [hlhs] at h2
  linarith

lemma abs_y_le_from_deriv {R δ : ℝ} (hδR : δ < R / 2) {y : ℝ → ℝ}
    (hy_c2 : ContDiffOn ℝ 2 y (Ioo 0 R))
    {g : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc 0 δ)
    (hg_int : IntervalIntegrable g volume t δ)
    (hbound : ∀ u ∈ Ioc 0 δ, |deriv y u| ≤ g u) :
    |y t| ≤ |y δ| + ∫ u in t..δ, g u := by
  have hy_diff : DifferentiableOn ℝ y (Ioo 0 R) :=
    hy_c2.differentiableOn (by norm_num)
  have hy'_c1 : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) :=
    hy_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hy'_cont : ContinuousOn (deriv y) (Ioo 0 R) := hy'_c1.continuousOn
  have hsub : Icc t δ ⊆ Ioo 0 R := fun u hu =>
    ⟨by linarith [ht.1, hu.1], by linarith [ht.1, ht.2, hu.2, hδR]⟩
  have hderiv : ∀ u ∈ uIcc t δ, HasDerivAt y (deriv y u) u := by
    intro u hu
    rw [Set.uIcc_of_le ht.2] at hu
    exact (hy_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hu))).hasDerivAt
  have hint_y' : IntervalIntegrable (deriv y) volume t δ :=
    (hy'_cont.mono (by rw [Set.uIcc_of_le ht.2]; exact hsub)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_y'
  have hy_sub : |y t| ≤ |y δ| + |y δ - y t| := by
    calc |y t| = |y δ - (y δ - y t)| := congrArg abs (by ring)
      _ ≤ |y δ| + |y δ - y t| := abs_sub _ _
  have hint_abs : |y δ - y t| ≤ ∫ u in t..δ, g u := by
    rw [← hftc]
    calc |∫ u in t..δ, deriv y u|
        ≤ ∫ u in t..δ, |deriv y u| := intervalIntegral.abs_integral_le_integral_abs ht.2
      _ ≤ ∫ u in t..δ, g u := by
          refine intervalIntegral.integral_mono_on ht.2 hint_y'.abs hg_int fun u hu => ?_
          exact hbound u ⟨lt_of_lt_of_le ht.1 hu.1, hu.2⟩
  linarith

lemma initial_deriv_bound {R a δ ev : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hδR : δ < R / 2)
    (hev : 0 ≤ ev) {θ y : ℝ → ℝ}
    (hθ_pos : ∀ t ∈ Ioc 0 δ, 0 < θ t)
    (hθ_win : ∀ t ∈ Ioc 0 δ, (1 / 2 : ℝ) * t ^ a ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hy_sq_int : IntegrableOn (fun t => θ t * (y t) ^ 2) (Ioo 0 R) volume)
    (habs_int : IntegrableOn (fun t => θ t * |y t|) (Ioc 0 δ) volume)
    (hflux_eq : ∀ t ∈ Ioc 0 δ, θ t * deriv y t = -ev * ∫ s in (0 : ℝ)..t, θ s * y s) :
    ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ t ∈ Ioc 0 δ, |deriv y t| ≤ C0 * t ^ ((1 - a) / 2) := by
  have hsub : Ioc 0 δ ⊆ Ioo 0 R := fun s hs => ⟨hs.1, by linarith [hs.2]⟩
  have hysq_δ : IntegrableOn (fun s => θ s * (y s) ^ 2) (Ioc 0 δ) volume :=
    hy_sq_int.mono_set hsub
  let I2 : ℝ := ∫ s in Ioc 0 δ, θ s * (y s) ^ 2
  have hI2_nn : 0 ≤ I2 := by
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    exact mul_nonneg (hθ_pos s hs).le (sq_nonneg _)
  let C0 : ℝ := 2 * ev * (2 / (a + 1) + I2 / 4)
  have hC0_nn : 0 ≤ C0 := by positivity
  refine ⟨C0, hC0_nn, fun t ht => ?_⟩
  have h1 := abs_deriv_le_from_flux hev hθ_pos hθ_win habs_int hflux_eq ht
  let c : ℝ := t ^ (-(a + 1) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht.1 _
  have ht_sub : Ioc 0 t ⊆ Ioc 0 δ := Ioc_subset_Ioc_right ht.2
  have hysq_t : IntegrableOn (fun s => θ s * (y s) ^ 2) (Ioc 0 t) volume :=
    hysq_δ.mono_set ht_sub
  have hpow_int : IntervalIntegrable (fun s : ℝ => s ^ a) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hpow_int_Ioc : IntegrableOn (fun s : ℝ => s ^ a) (Ioc 0 t) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hpow_int
  have hbound_int : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤
      c * (2 * t ^ (a + 1) / (a + 1)) + (1 / (4 * c)) * I2 := by
    rw [intervalIntegral.integral_of_le ht.1.le]
    have hpt : ∀ s ∈ Ioc 0 t,
        θ s * |y s| ≤ c * (2 * s ^ a) + (1 / (4 * c)) * (θ s * (y s) ^ 2) := by
      intro s hs
      have hθs_pos : 0 < θ s := hθ_pos s (ht_sub hs)
      have hθs_le : θ s ≤ 2 * s ^ a := (hθ_win s (ht_sub hs)).2
      have hamgm : |y s| ≤ c + (1 / (4 * c)) * (y s) ^ 2 := by
        have hsq : 0 ≤ (2 * c - |y s|) ^ 2 := sq_nonneg _
        have habsq : |y s| ^ 2 = (y s) ^ 2 := sq_abs (y s)
        have h4c : 0 < 4 * c := by positivity
        have : 4 * c * |y s| ≤ 4 * c * c + (y s) ^ 2 := by nlinarith
        have hdiv := (le_div_iff₀' h4c).mpr (by linarith : 4 * c * |y s| ≤ 4 * c * c + (y s) ^ 2)
        have hrhs : (4 * c * c + (y s) ^ 2) / (4 * c) = c + (1 / (4 * c)) * (y s) ^ 2 := by
          field_simp [hc_pos.ne']
        linarith
      have hmul := mul_le_mul_of_nonneg_left hamgm hθs_pos.le
      have hc2 : θ s * c ≤ c * (2 * s ^ a) := by nlinarith
      linarith
    have hint_rhs : IntegrableOn (fun s => c * (2 * s ^ a) + (1 / (4 * c)) * (θ s * (y s) ^ 2))
        (Ioc 0 t) volume :=
      ((hpow_int_Ioc.const_mul 2).const_mul c).add (hysq_t.const_mul (1 / (4 * c)))
    have hmono := setIntegral_mono_on (habs_int.mono_set ht_sub) hint_rhs measurableSet_Ioc hpt
    rw [integral_add ((hpow_int_Ioc.const_mul 2).const_mul c) (hysq_t.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    have hpow_val : ∫ s in Ioc 0 t, s ^ a = t ^ (a + 1) / (a + 1) := by
      rw [← intervalIntegral.integral_of_le ht.1.le, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero]
    have hysq_le : ∫ s in Ioc 0 t, θ s * (y s) ^ 2 ≤ I2 := by
      refine setIntegral_mono_set hysq_δ ?_ (Eventually.of_forall ht_sub)
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (hθ_pos s hs).le (sq_nonneg _)
    rw [hpow_val] at hmono
    have hterm1 : c * (2 * (t ^ (a + 1) / (a + 1))) = c * (2 * t ^ (a + 1) / (a + 1)) := by ring
    have hterm2 : (1 / (4 * c)) * (∫ s in Ioc 0 t, θ s * (y s) ^ 2) ≤ (1 / (4 * c)) * I2 :=
      mul_le_mul_of_nonneg_left hysq_le (by positivity)
    linarith
  have hc_mul : c * (2 * t ^ (a + 1) / (a + 1)) = (2 / (a + 1)) * t ^ ((a + 1) / 2) := by
    dsimp [c]
    have hadd : t ^ (-(a + 1) / 2) * t ^ (a + 1) = t ^ ((a + 1) / 2) := by
      rw [← Real.rpow_add ht.1]
      congr 1; ring
    calc t ^ (-(a + 1) / 2) * (2 * t ^ (a + 1) / (a + 1))
        = (2 / (a + 1)) * (t ^ (-(a + 1) / 2) * t ^ (a + 1)) := by ring
      _ = (2 / (a + 1)) * t ^ ((a + 1) / 2) := by rw [hadd]
  have hc_inv : (1 / (4 * c)) * I2 = (I2 / 4) * t ^ ((a + 1) / 2) := by
    dsimp [c]
    have hinv : (t ^ (-(a + 1) / 2))⁻¹ = t ^ ((a + 1) / 2) := by
      rw [← Real.rpow_neg ht.1.le]
      congr 1; ring
    calc (1 / (4 * t ^ (-(a + 1) / 2))) * I2
        = (I2 / 4) * (t ^ (-(a + 1) / 2))⁻¹ := by ring
      _ = (I2 / 4) * t ^ ((a + 1) / 2) := by rw [hinv]
  have hcomb : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤ (2 / (a + 1) + I2 / 4) * t ^ ((a + 1) / 2) := by
    linarith
  have hrpow_final : t ^ (-a) * t ^ ((a + 1) / 2) = t ^ ((1 - a) / 2) := by
    rw [← Real.rpow_add ht.1]
    congr 1; ring
  calc |deriv y t|
      ≤ 2 * ev * t ^ (-a) * ∫ s in (0 : ℝ)..t, θ s * |y s| := h1
    _ ≤ 2 * ev * t ^ (-a) * ((2 / (a + 1) + I2 / 4) * t ^ ((a + 1) / 2)) :=
        mul_le_mul_of_nonneg_left hcomb
          (mul_nonneg (mul_nonneg (by norm_num) hev) (Real.rpow_nonneg ht.1.le _))
    _ = C0 * (t ^ (-a) * t ^ ((a + 1) / 2)) := by dsimp [C0]; ring
    _ = C0 * t ^ ((1 - a) / 2) := by rw [hrpow_final]

lemma y_bounded_near_zero {R a δ ev : ℝ} (hR : 0 < R) (ha : 0 < a) (hδ : 0 < δ)
    (hδR : δ < R / 2) (hδ1 : δ < 1) (hev : 0 ≤ ev) {θ y : ℝ → ℝ}
    (hθ_pos : ∀ t ∈ Ioc 0 δ, 0 < θ t)
    (hθ_win : ∀ t ∈ Ioc 0 δ, (1 / 2 : ℝ) * t ^ a ≤ θ t ∧ θ t ≤ 2 * t ^ a)
    (hy_c2 : ContDiffOn ℝ 2 y (Ioo 0 R))
    (hy_sq_int : IntegrableOn (fun t => θ t * (y t) ^ 2) (Ioo 0 R) volume)
    (habs_int : IntegrableOn (fun t => θ t * |y t|) (Ioc 0 δ) volume)
    (hflux_eq : ∀ t ∈ Ioc 0 δ, θ t * deriv y t = -ev * ∫ s in (0 : ℝ)..t, θ s * y s) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 δ, |y t| ≤ M := by
  obtain ⟨C0, hC0_nn, hC0⟩ := initial_deriv_bound ha hδ hδR hev hθ_pos hθ_win hy_sq_int habs_int hflux_eq
  by_cases ha3 : a < 3
  · let M := |y δ| + C0 * (δ ^ ((3 - a) / 2) / ((3 - a) / 2))
    have hM_nn : 0 ≤ M := by
      have hpos : 0 < (3 - a) / 2 := by linarith
      have hrp : 0 ≤ δ ^ ((3 - a) / 2) := Real.rpow_nonneg hδ.le _
      positivity
    refine ⟨M, hM_nn, fun t ht => ?_⟩
    have hg_int : IntervalIntegrable (fun u : ℝ => C0 * u ^ ((1 - a) / 2)) volume t δ :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul C0
    have hy_le := abs_y_le_from_deriv hδR hy_c2 ht hg_int hC0
    have hint_val : ∫ u in t..δ, C0 * u ^ ((1 - a) / 2) ≤ C0 * (δ ^ ((3 - a) / 2) / ((3 - a) / 2)) := by
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
      have h1 : (1 - a) / 2 + 1 = (3 - a) / 2 := by ring
      rw [h1]
      have ht_nn : 0 ≤ t ^ ((3 - a) / 2) := Real.rpow_nonneg ht.1.le _
      have hden : 0 < (3 - a) / 2 := by linarith
      have hsub_le : (δ ^ ((3 - a) / 2) - t ^ ((3 - a) / 2)) / ((3 - a) / 2) ≤
          δ ^ ((3 - a) / 2) / ((3 - a) / 2) :=
        div_le_div_of_nonneg_right (by linarith) hden.le
      exact mul_le_mul_of_nonneg_left hsub_le hC0_nn
    dsimp [M]; linarith
  · push Not at ha3
    have hinit : ∃ M0 : ℝ, 0 ≤ M0 ∧ ∀ t ∈ Ioc 0 δ, |y t| ≤ M0 * t ^ (-(a / 2 - 1)) := by
      let M0 := |y δ| + C0 / (a / 2 - 1)
      have hden : 0 < a / 2 - 1 := by linarith
      have hM0_nn : 0 ≤ M0 := by positivity
      refine ⟨M0, hM0_nn, fun t ht => ?_⟩
      have hg_int : IntervalIntegrable (fun u : ℝ => C0 * u ^ (-a / 2)) volume t δ := by
        refine (intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)).const_mul C0
        rw [Set.uIcc_of_le ht.2]
        intro h0
        linarith [h0.1, ht.1]
      have hbound_u : ∀ u ∈ Ioc 0 δ, |deriv y u| ≤ C0 * u ^ (-a / 2) := by
        intro u hu
        have hu1 : u ≤ 1 := by linarith [hu.2]
        have hpow : u ^ ((1 - a) / 2) ≤ u ^ (-a / 2) :=
          Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (by linarith)
        exact (hC0 u hu).trans (mul_le_mul_of_nonneg_left hpow hC0_nn)
      have hy_le := abs_y_le_from_deriv hδR hy_c2 ht hg_int hbound_u
      have hint_val : ∫ u in t..δ, C0 * u ^ (-a / 2) ≤ (C0 / (a / 2 - 1)) * t ^ (-(a / 2 - 1)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le ht.2]; intro h0; linarith [h0.1, ht.1]⟩)]
        have hexp : -a / 2 + 1 = -(a / 2 - 1) := by ring
        rw [hexp]
        have hδ_nn : 0 ≤ δ ^ (-(a / 2 - 1)) := Real.rpow_nonneg hδ.le _
        have hfrac : (δ ^ (-(a / 2 - 1)) - t ^ (-(a / 2 - 1))) / (-(a / 2 - 1)) ≤
            t ^ (-(a / 2 - 1)) / (a / 2 - 1) := by
          have h1 : (δ ^ (-(a / 2 - 1)) - t ^ (-(a / 2 - 1))) / (-(a / 2 - 1)) =
              (t ^ (-(a / 2 - 1)) - δ ^ (-(a / 2 - 1))) / (a / 2 - 1) := by
            field_simp [hden.ne']; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith) hden.le
        calc C0 * ((δ ^ (-(a / 2 - 1)) - t ^ (-(a / 2 - 1))) / (-(a / 2 - 1)))
            ≤ C0 * (t ^ (-(a / 2 - 1)) / (a / 2 - 1)) := mul_le_mul_of_nonneg_left hfrac hC0_nn
          _ = (C0 / (a / 2 - 1)) * t ^ (-(a / 2 - 1)) := by ring
      have ht_ge1 : 1 ≤ t ^ (-(a / 2 - 1)) := by
        have ht1 : t ≤ 1 := by linarith [ht.2]
        simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (show -(a / 2 - 1) ≤ 0 by linarith)
      have hyδ_le : |y δ| ≤ |y δ| * t ^ (-(a / 2 - 1)) := by
        nlinarith [abs_nonneg (y δ)]
      calc |y t| ≤ |y δ| + ∫ u in t..δ, C0 * u ^ (-a / 2) := hy_le
        _ ≤ |y δ| * t ^ (-(a / 2 - 1)) + (C0 / (a / 2 - 1)) * t ^ (-(a / 2 - 1)) := by linarith
        _ = M0 * t ^ (-(a / 2 - 1)) := by dsimp [M0]; ring
    have hboot : ∀ (n : ℕ) (β : ℝ), 0 ≤ β → β < a → β ≤ (3 / 2 : ℝ) * n →
        (∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 δ, |y t| ≤ M * t ^ (-β)) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Ioc 0 δ, |y t| ≤ M := by
      intro n
      induction n with
      | zero =>
        rintro β hβ0 _ hβle ⟨M, hMnn, hM⟩
        have hβ : β = 0 := by linarith
        subst hβ
        refine ⟨M, hMnn, fun t ht => ?_⟩
        simpa using hM t ht
      | succ n ih =>
        rintro β hβ0 hβa hβle ⟨M, hMnn, hM⟩
        have hderiv_step : ∀ t ∈ Ioc 0 δ,
            |deriv y t| ≤ (4 * ev * M / (a - β + 1)) * t ^ (1 - β) := by
          intro t ht
          have h1 := abs_deriv_le_from_flux hev hθ_pos hθ_win habs_int hflux_eq ht
          have ht_sub : Ioc 0 t ⊆ Ioc 0 δ := Ioc_subset_Ioc_right ht.2
          have hpow_int : IntervalIntegrable (fun s : ℝ => 2 * M * s ^ (a - β)) volume 0 t :=
            (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 * M)
          have hbound_s : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤
              2 * M * (t ^ (a - β + 1) / (a - β + 1)) := by
            have hmono : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤ ∫ s in (0 : ℝ)..t, 2 * M * s ^ (a - β) := by
              rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
              refine setIntegral_mono_on (habs_int.mono_set ht_sub)
                ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hpow_int)
                measurableSet_Ioc fun s hs => ?_
              have hθs : θ s ≤ 2 * s ^ a := (hθ_win s (ht_sub hs)).2
              have hys : |y s| ≤ M * s ^ (-β) := hM s (ht_sub hs)
              have hadd : s ^ a * s ^ (-β) = s ^ (a - β) := by
                rw [← Real.rpow_add hs.1, ← sub_eq_add_neg]
              calc θ s * |y s| ≤ (2 * s ^ a) * (M * s ^ (-β)) :=
                    mul_le_mul hθs hys (abs_nonneg _)
                      (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
                _ = 2 * M * (s ^ a * s ^ (-β)) := by ring
                _ = 2 * M * s ^ (a - β) := by rw [hadd]
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
              Real.zero_rpow (by linarith), sub_zero] at hmono
            exact hmono
          have hexp : t ^ (-a) * t ^ (a - β + 1) = t ^ (1 - β) := by
            rw [← Real.rpow_add ht.1]; congr 1; ring
          calc |deriv y t|
              ≤ 2 * ev * t ^ (-a) * ∫ s in (0 : ℝ)..t, θ s * |y s| := h1
            _ ≤ 2 * ev * t ^ (-a) * (2 * M * (t ^ (a - β + 1) / (a - β + 1))) :=
                mul_le_mul_of_nonneg_left hbound_s
                  (mul_nonneg (mul_nonneg (by norm_num) hev) (Real.rpow_nonneg ht.1.le _))
            _ = (4 * ev * M / (a - β + 1)) * (t ^ (-a) * t ^ (a - β + 1)) := by ring
            _ = (4 * ev * M / (a - β + 1)) * t ^ (1 - β) := by rw [hexp]
        let C1 := 4 * ev * M / (a - β + 1)
        have hC1_nn : 0 ≤ C1 := by
          have : 0 < a - β + 1 := by linarith
          positivity
        by_cases hβ32 : β ≤ 3 / 2
        · let M' := |y δ| + C1 * (2 * δ ^ (1 / 2 : ℝ))
          have hM'_nn : 0 ≤ M' := by
            have : 0 ≤ δ ^ (1 / 2 : ℝ) := Real.rpow_nonneg hδ.le _
            positivity
          refine ⟨M', hM'_nn, fun t ht => ?_⟩
          have hg_int : IntervalIntegrable (fun u : ℝ => C1 * u ^ (-(1 / 2 : ℝ))) volume t δ :=
            (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul C1
          have hbound_u : ∀ u ∈ Ioc 0 δ, |deriv y u| ≤ C1 * u ^ (-(1 / 2 : ℝ)) := by
            intro u hu
            have hu1 : u ≤ 1 := by linarith [hu.2]
            have hpow : u ^ (1 - β) ≤ u ^ (-(1 / 2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (by linarith)
            exact (hderiv_step u hu).trans (mul_le_mul_of_nonneg_left hpow hC1_nn)
          have hy_le := abs_y_le_from_deriv hδR hy_c2 ht hg_int hbound_u
          have hint_val : ∫ u in t..δ, C1 * u ^ (-(1 / 2 : ℝ)) ≤ C1 * (2 * δ ^ (1 / 2 : ℝ)) := by
            rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
            have h1 : -(1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) := by norm_num
            rw [h1]
            have ht_nn : 0 ≤ t ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.1.le _
            have hdiv : (δ ^ (1 / 2 : ℝ) - t ^ (1 / 2 : ℝ)) / (1 / 2 : ℝ) ≤ 2 * δ ^ (1 / 2 : ℝ) := by
              linarith
            exact mul_le_mul_of_nonneg_left hdiv hC1_nn
          dsimp [M']; linarith
        · push Not at hβ32
          let β' := β - 3 / 2
          have hβ'0 : 0 ≤ β' := by dsimp [β']; linarith
          have hβ'a : β' < a := by dsimp [β']; linarith
          have hβ'le : β' ≤ (3 / 2 : ℝ) * n := by
            push_cast at hβle
            dsimp [β']
            linarith
          apply ih β' hβ'0 hβ'a hβ'le
          let M' := |y δ| + C1 / (β - 3 / 2)
          have hden : 0 < β - 3 / 2 := by linarith
          have hM'_nn : 0 ≤ M' := by positivity
          refine ⟨M', hM'_nn, fun t ht => ?_⟩
          have hg_int : IntervalIntegrable (fun u : ℝ => C1 * u ^ (1 / 2 - β)) volume t δ := by
            refine (intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)).const_mul C1
            rw [Set.uIcc_of_le ht.2]
            intro h0
            linarith [h0.1, ht.1]
          have hbound_u : ∀ u ∈ Ioc 0 δ, |deriv y u| ≤ C1 * u ^ (1 / 2 - β) := by
            intro u hu
            have hu1 : u ≤ 1 := by linarith [hu.2]
            have hpow : u ^ (1 - β) ≤ u ^ (1 / 2 - β) :=
              Real.rpow_le_rpow_of_exponent_ge hu.1 hu1 (by linarith)
            exact (hderiv_step u hu).trans (mul_le_mul_of_nonneg_left hpow hC1_nn)
          have hy_le := abs_y_le_from_deriv hδR hy_c2 ht hg_int hbound_u
          have hint_val : ∫ u in t..δ, C1 * u ^ (1 / 2 - β) ≤ (C1 / (β - 3 / 2)) * t ^ (-β') := by
            rw [intervalIntegral.integral_const_mul,
              integral_rpow (Or.inr ⟨by linarith, by rw [Set.uIcc_of_le ht.2]; intro h0; linarith [h0.1, ht.1]⟩)]
            have hexp : 1 / 2 - β + 1 = -β' := by dsimp [β']; ring
            rw [hexp]
            have hδ_nn : 0 ≤ δ ^ (-β') := Real.rpow_nonneg hδ.le _
            have hfrac : (δ ^ (-β') - t ^ (-β')) / (-β') ≤ t ^ (-β') / (β - 3 / 2) := by
              have h1 : (δ ^ (-β') - t ^ (-β')) / (-β') = (t ^ (-β') - δ ^ (-β')) / (β - 3 / 2) := by
                dsimp [β']; field_simp [hden.ne']; ring
              rw [h1]
              exact div_le_div_of_nonneg_right (by linarith) hden.le
            calc C1 * ((δ ^ (-β') - t ^ (-β')) / (-β'))
                ≤ C1 * (t ^ (-β') / (β - 3 / 2)) := mul_le_mul_of_nonneg_left hfrac hC1_nn
              _ = (C1 / (β - 3 / 2)) * t ^ (-β') := by ring
          have ht_ge1 : 1 ≤ t ^ (-β') := by
            have ht1 : t ≤ 1 := by linarith [ht.2]
            simpa using Real.rpow_le_rpow_of_exponent_ge ht.1 ht1 (show -β' ≤ 0 by linarith)
          have hyδ_le : |y δ| ≤ |y δ| * t ^ (-β') := by nlinarith [abs_nonneg (y δ)]
          calc |y t| ≤ |y δ| + ∫ u in t..δ, C1 * u ^ (1 / 2 - β) := hy_le
            _ ≤ |y δ| * t ^ (-β') + (C1 / (β - 3 / 2)) * t ^ (-β') := by linarith
            _ = M' * t ^ (-β') := by dsimp [M']; ring
    obtain ⟨n, hn⟩ := exists_nat_gt ((a / 2 - 1) / (3 / 2 : ℝ))
    have hβle : a / 2 - 1 ≤ (3 / 2 : ℝ) * n := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 3 / 2 by norm_num)).mp hn
      linarith
    exact hboot n (a / 2 - 1) (by linarith) (by linarith) hβle hinit

lemma left_neumann_limit {R a : ℝ} (hR : 0 < R) (ha : 0 < a) {θ y : ℝ → ℝ} {ev : ℝ}
    (hθ_smooth : ContDiffOn ℝ ∞ θ (Ioo 0 R))
    (hθ_pos : ∀ t ∈ Ioo 0 R, 0 < θ t)
    (hθ_tend : Tendsto (fun t => θ t / t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1))
    (hev : 0 ≤ ev)
    (hy_c2 : ContDiffOn ℝ 2 y (Ioo 0 R))
    (hy_lp : MemLp y 2 (weightedMeasure R θ))
    (hode : ∀ t ∈ Ioo 0 R, deriv (fun s => θ s * deriv y s) t + ev * θ t * y t = 0)
    (hflux : Tendsto (fun t => θ t * deriv y t) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    ∃ (L₀ δ C : ℝ), 0 < δ ∧ δ < R / 2 ∧ 0 ≤ C ∧
      ∀ t ∈ Ioc 0 δ, |y t - L₀| ≤ C * t ^ 2 := by
  have hy_sq_int := integrableOn_theta_mul_sq hθ_smooth.continuousOn hθ_pos hy_c2.continuousOn hy_lp
  obtain ⟨δ, hδ, hδR, hδ1, hθ_win⟩ := exists_left_window hR hθ_tend
  obtain ⟨habs_int, hflux_eq⟩ := flux_integral_formula hR ha hδ hδR hδ1 hθ_smooth hθ_pos hθ_win
    hy_c2 hy_sq_int hode hflux
  have hθ_pos_δ : ∀ t ∈ Ioc 0 δ, 0 < θ t := fun t ht => hθ_pos t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨M, hMnn, hM⟩ := y_bounded_near_zero hR ha hδ hδR hδ1 hev hθ_pos_δ hθ_win
    hy_c2 hy_sq_int habs_int hflux_eq
  let C : ℝ := 4 * ev * M / (a + 1)
  have hC_nn : 0 ≤ C := by positivity
  have hderiv_lin : ∀ t ∈ Ioc 0 δ, |deriv y t| ≤ C * t := by
    intro t ht
    have h1 := abs_deriv_le_from_flux hev hθ_pos_δ hθ_win habs_int hflux_eq ht
    have ht_sub : Ioc 0 t ⊆ Ioc 0 δ := Ioc_subset_Ioc_right ht.2
    have hpow_int : IntervalIntegrable (fun s : ℝ => 2 * M * s ^ a) volume 0 t :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul (2 * M)
    have hbound_s : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤ 2 * M * (t ^ (a + 1) / (a + 1)) := by
      have hmono : ∫ s in (0 : ℝ)..t, θ s * |y s| ≤ ∫ s in (0 : ℝ)..t, 2 * M * s ^ a := by
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le]
        refine setIntegral_mono_on (habs_int.mono_set ht_sub)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hpow_int)
          measurableSet_Ioc fun s hs => ?_
        calc θ s * |y s| ≤ (2 * s ^ a) * M :=
              mul_le_mul (hθ_win s (ht_sub hs)).2 (hM s (ht_sub hs)) (abs_nonneg _)
                (mul_nonneg (by norm_num) (Real.rpow_nonneg hs.1.le _))
          _ = 2 * M * s ^ a := by ring
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        Real.zero_rpow (by linarith), sub_zero] at hmono
      exact hmono
    have hexp : t ^ (-a) * t ^ (a + 1) = t := by
      rw [← Real.rpow_add ht.1]
      have h : -a + (a + 1) = 1 := by ring
      rw [h, Real.rpow_one]
    calc |deriv y t|
        ≤ 2 * ev * t ^ (-a) * ∫ s in (0 : ℝ)..t, θ s * |y s| := h1
      _ ≤ 2 * ev * t ^ (-a) * (2 * M * (t ^ (a + 1) / (a + 1))) :=
          mul_le_mul_of_nonneg_left hbound_s
            (mul_nonneg (mul_nonneg (by norm_num) hev) (Real.rpow_nonneg ht.1.le _))
      _ = C * (t ^ (-a) * t ^ (a + 1)) := by dsimp [C]; ring
      _ = C * t := by rw [hexp]
  have hy_diff : DifferentiableOn ℝ y (Ioo 0 R) :=
    hy_c2.differentiableOn (by norm_num)
  have hy'_c1 : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) :=
    hy_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hy'_cont : ContinuousOn (deriv y) (Ioo 0 R) := hy'_c1.continuousOn
  have hlip : ∀ u v : ℝ, 0 < u → u ≤ v → v ≤ δ → |y v - y u| ≤ C * v * (v - u) := by
    intro u v hu huv hv
    have hsub : Icc u v ⊆ Ioo 0 R := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hderiv : ∀ s ∈ uIcc u v, HasDerivAt y (deriv y s) s := by
      intro s hs
      rw [Set.uIcc_of_le huv] at hs
      exact (hy_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub hs))).hasDerivAt
    have hint : IntervalIntegrable (deriv y) volume u v :=
      (hy'_cont.mono (by rw [Set.uIcc_of_le huv]; exact hsub)).intervalIntegrable
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    calc |∫ s in u..v, deriv y s|
        ≤ ∫ s in u..v, |deriv y s| := intervalIntegral.abs_integral_le_integral_abs huv
      _ ≤ ∫ s in u..v, (C * v) := by
          refine intervalIntegral.integral_mono_on huv hint.abs intervalIntegrable_const fun s hs => ?_
          have hlin := hderiv_lin s ⟨lt_of_lt_of_le hu hs.1, hs.2.trans hv⟩
          have : C * s ≤ C * v := mul_le_mul_of_nonneg_left hs.2 hC_nn
          linarith
      _ = C * v * (v - u) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  let seq : ℕ → ℝ := fun n => δ / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n => div_pos hδ (by positivity)
  have hseq_le : ∀ n : ℕ, seq n ≤ δ := fun n => by
    dsimp [seq]
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_tend : Tendsto seq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq, div_eq_mul_inv] using tendsto_const_nhds.mul h1
  have hcauchy : CauchySeq (fun n => y (seq n)) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hε' : 0 < ε / (C * δ + 1) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hseq_tend (ε / (C * δ + 1)) hε'
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hdist_le : |y (seq m) - y (seq n)| ≤ C * δ * |seq m - seq n| := by
      rcases le_total (seq m) (seq n) with hmn | hnm
      · rw [abs_sub_comm (y (seq m)), abs_sub_comm (seq m), abs_of_nonneg (sub_nonneg.mpr hmn)]
        have h1 := hlip (seq m) (seq n) (hseq_pos m) hmn (hseq_le n)
        have h2 : C * seq n * (seq n - seq m) ≤ C * δ * (seq n - seq m) := by
          have : C * seq n ≤ C * δ := mul_le_mul_of_nonneg_left (hseq_le n) hC_nn
          exact mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hmn)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr hnm)]
        have h1 := hlip (seq n) (seq m) (hseq_pos n) hnm (hseq_le m)
        have h2 : C * seq m * (seq m - seq n) ≤ C * δ * (seq m - seq n) := by
          have : C * seq m ≤ C * δ := mul_le_mul_of_nonneg_left (hseq_le m) hC_nn
          exact mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hnm)
        linarith
    have hm_lt : seq m < ε / (C * δ + 1) := by
      have := hN m hm
      rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos m)] at this
      exact this
    have hn_lt : seq n < ε / (C * δ + 1) := by
      have := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_pos (hseq_pos n)] at this
      exact this
    have hdiff_lt : |seq m - seq n| < ε / (C * δ + 1) := by
      rw [abs_lt]
      constructor <;> linarith [hseq_pos m, hseq_pos n]
    have hpos_cd : 0 < C * δ + 1 := by positivity
    have h1 : C * δ * |seq m - seq n| ≤ C * δ * (ε / (C * δ + 1)) :=
      mul_le_mul_of_nonneg_left hdiff_lt.le (by positivity)
    have h2 : C * δ * (ε / (C * δ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ hpos_cd]
      nlinarith
    linarith
  obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨L₀, δ, C, hδ, hδR, hC_nn, fun t ht => ?_⟩
  have hlim_abs : Tendsto (fun n => |y t - y (seq n)|) atTop (𝓝 |y t - L₀|) :=
    (tendsto_const_nhds.sub hL₀).abs
  have hlim_rhs : Tendsto (fun n => C * t * (t - seq n)) atTop (𝓝 (C * t ^ 2)) := by
    have h := (tendsto_const_nhds (x := C * t)).mul ((tendsto_const_nhds (x := t)).sub hseq_tend)
    simpa [sub_zero, sq, mul_assoc] using h
  have hev_le : ∀ᶠ n in atTop, |y t - y (seq n)| ≤ C * t * (t - seq n) := by
    have hev_lt : ∀ᶠ n in atTop, seq n < t := hseq_tend.eventually (Iio_mem_nhds ht.1)
    filter_upwards [hev_lt] with n hn
    exact hlip (seq n) t (hseq_pos n) hn.le ht.2
  exact le_of_tendsto_of_tendsto hlim_abs hlim_rhs hev_le

lemma reflection_eigenfunction {R a ev : ℝ} (hR : 0 < R) {θ y : ℝ → ℝ}
    (hθ_smooth : ContDiffOn ℝ ∞ θ (Ioo 0 R))
    (hθ_pos : ∀ t ∈ Ioo 0 R, 0 < θ t)
    (hθ_right : Tendsto (fun t => θ t / (R - t) ^ a) (𝓝[<] R) (𝓝 1))
    (hy_c2 : ContDiffOn ℝ 2 y (Ioo 0 R))
    (hy_lp : MemLp y 2 (weightedMeasure R θ))
    (hode : ∀ t ∈ Ioo 0 R, deriv (fun s => θ s * deriv y s) t + ev * θ t * y t = 0)
    (hfluxR : Tendsto (fun t => θ t * deriv y t) (𝓝[<] R) (𝓝 0)) :
    let θr : ℝ → ℝ := fun t => θ (R - t)
    let yr : ℝ → ℝ := fun t => y (R - t)
    ContDiffOn ℝ ∞ θr (Ioo 0 R) ∧
      (∀ t ∈ Ioo 0 R, 0 < θr t) ∧
      Tendsto (fun t => θr t / t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ContDiffOn ℝ 2 yr (Ioo 0 R) ∧
      MemLp yr 2 (weightedMeasure R θr) ∧
      (∀ t ∈ Ioo 0 R, deriv (fun s => θr s * deriv yr s) t + ev * θr t * yr t = 0) ∧
      Tendsto (fun t => θr t * deriv yr t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro θr yr
  have hmaps : MapsTo (fun t : ℝ => R - t) (Ioo 0 R) (Ioo 0 R) := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub_smooth : ContDiff ℝ ∞ (fun t : ℝ => R - t) := contDiff_const.sub contDiff_id
  have hθr_smooth : ContDiffOn ℝ ∞ θr (Ioo 0 R) :=
    hθ_smooth.comp hsub_smooth.contDiffOn hmaps
  have hθr_pos : ∀ t ∈ Ioo 0 R, 0 < θr t := fun t ht => hθ_pos (R - t) (hmaps ht)
  have htend_sub : Tendsto (fun t : ℝ => R - t) (𝓝[>] (0 : ℝ)) (𝓝[<] R) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ => R - t) (𝓝 (0 : ℝ)) (𝓝 R) := by
        simpa using (tendsto_const_nhds (x := R)).sub (tendsto_id (x := 𝓝 (0 : ℝ)))
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change R - t < R
      linarith [show 0 < t from ht]
  have hθr_tend : Tendsto (fun t => θr t / t ^ a) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hcomp := hθ_right.comp htend_sub
    refine hcomp.congr fun t => ?_
    simp [θr]
  have hsub_c2 : ContDiff ℝ 2 (fun t : ℝ => R - t) := contDiff_const.sub contDiff_id
  have hyr_c2 : ContDiffOn ℝ 2 yr (Ioo 0 R) :=
    hy_c2.comp hsub_c2.contDiffOn hmaps
  have hy_diff : DifferentiableOn ℝ y (Ioo 0 R) :=
    hy_c2.differentiableOn (by norm_num)
  have hderiv_yr : ∀ t ∈ Ioo 0 R, deriv yr t = -deriv y (R - t) := by
    intro t ht
    have h1 : HasDerivAt y (deriv y (R - t)) (R - t) :=
      (hy_diff.differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => R - s) (-1) t := (hasDerivAt_id t).const_sub R
    have h3 : HasDerivAt yr (deriv y (R - t) * (-1)) t := h1.comp t h2
    simpa [mul_neg, mul_one] using h3.deriv
  have hode_r : ∀ t ∈ Ioo 0 R, deriv (fun s => θr s * deriv yr s) t + ev * θr t * yr t = 0 := by
    intro t ht
    have hF_eq : (fun s => θr s * deriv yr s) =ᶠ[𝓝 t]
        (fun s => -(θ (R - s) * deriv y (R - s))) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [hderiv_yr s hs]
      dsimp [θr]
      ring
    rw [hF_eq.deriv_eq]
    have hθ_diff : DifferentiableOn ℝ θ (Ioo 0 R) := hθ_smooth.differentiableOn (by simp)
    have hy'_c1 : ContDiffOn ℝ 1 (deriv y) (Ioo 0 R) :=
      hy_c2.deriv_of_isOpen isOpen_Ioo (by norm_num)
    have hy'_diff : DifferentiableOn ℝ (deriv y) (Ioo 0 R) :=
      hy'_c1.differentiableOn (by norm_num)
    have hdF : HasDerivAt (fun u => θ u * deriv y u) (deriv (fun u => θ u * deriv y u) (R - t)) (R - t) :=
      ((hθ_diff.differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht))).mul
        (hy'_diff.differentiableAt (isOpen_Ioo.mem_nhds (hmaps ht)))).hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => R - s) (-1) t := (hasDerivAt_id t).const_sub R
    have h3 : HasDerivAt (fun s : ℝ => -(θ (R - s) * deriv y (R - s)))
        (deriv (fun u => θ u * deriv y u) (R - t)) t := by
      have hc : HasDerivAt (fun s : ℝ => θ (R - s) * deriv y (R - s))
          (deriv (fun u => θ u * deriv y u) (R - t) * (-1)) t := hdF.comp t h2
      have hneg := hc.fun_neg
      simpa using hneg
    rw [h3.deriv]
    exact hode (R - t) (hmaps ht)
  have hflux_r : Tendsto (fun t => θr t * deriv yr t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := (hfluxR.comp htend_sub).neg
    rw [neg_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hR] with t ht
    change -(θ (R - t) * deriv y (R - t)) = θr t * deriv yr t
    rw [hderiv_yr t ht]
    dsimp [θr]
    ring
  have hyr_lp : MemLp yr 2 (weightedMeasure R θr) := by
    have hmp : MeasurePreserving (fun t : ℝ => R - t) (volume.restrict (Ioo 0 R)) (volume.restrict (Ioo 0 R)) := by
      have h1 : MeasurePreserving (fun t : ℝ => R - t) volume volume :=
        Measure.measurePreserving_sub_left volume R
      have hpre : (fun t : ℝ => R - t) ⁻¹' Ioo 0 R = Ioo 0 R := by
        ext t; simp [Set.mem_Ioo]
      have h2 := h1.restrict_preimage (s := Ioo 0 R) isOpen_Ioo.measurableSet
      rw [hpre] at h2
      exact h2
    have hmeas_θr : AEMeasurable (fun t => ENNReal.ofReal (θr t)) (volume.restrict (Ioo 0 R)) :=
      (hθr_smooth.continuousOn.aemeasurable isOpen_Ioo.measurableSet).ennreal_ofReal
    have hmeas_θ : AEMeasurable (fun t => ENNReal.ofReal (θ t)) (volume.restrict (Ioo 0 R)) :=
      (hθ_smooth.continuousOn.aemeasurable isOpen_Ioo.measurableSet).ennreal_ofReal
    have haesm : AEStronglyMeasurable yr (weightedMeasure R θr) := by
      have h1 : AEStronglyMeasurable yr (volume.restrict (Ioo 0 R)) :=
        hyr_c2.continuousOn.aestronglyMeasurable isOpen_Ioo.measurableSet
      exact h1.mono_ac (withDensity_absolutelyContinuous _ _)
    refine ⟨haesm, ?_⟩
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    have hhy := hy_lp.2
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hhy
    have hlint_eq : (∫⁻ t, ‖yr t‖ₑ ^ (2 : ℝ) ∂(weightedMeasure R θr)) =
        ∫⁻ t, ‖y t‖ₑ ^ (2 : ℝ) ∂(weightedMeasure R θ) := by
      rw [weightedMeasure, weightedMeasure,
        lintegral_withDensity_eq_lintegral_mul₀ hmeas_θr
          ((hyr_c2.continuousOn.aemeasurable isOpen_Ioo.measurableSet).enorm.pow_const _),
        lintegral_withDensity_eq_lintegral_mul₀ hmeas_θ
          ((hy_c2.continuousOn.aemeasurable isOpen_Ioo.measurableSet).enorm.pow_const _)]
      have hcomp := hmp.lintegral_comp_emb (Homeomorph.subLeft R).measurableEmbedding
        (fun t => ENNReal.ofReal (θ t) * ‖y t‖ₑ ^ (2 : ℝ))
      exact hcomp
    simp only [ENNReal.toReal_ofNat] at hhy ⊢
    rw [hlint_eq]
    exact hhy
  exact ⟨hθr_smooth, hθr_pos, hθr_tend, hyr_c2, hyr_lp, hode_r, hflux_r⟩

theorem main_proof :
    ∀ R a : ℝ, 0 < R → 0 < a →
    ∀ θ : ℝ → ℝ,
      ContDiffOn ℝ ∞ θ (Set.Ioo 0 R) →
      (∀ t ∈ Set.Ioo 0 R, 0 < θ t) → HasPowerEndpoints R a θ →
    ∀ eigenvalue : ℝ, 0 ≤ eigenvalue → ∀ y : ℝ → ℝ,
      IsEigenfunction R θ eigenvalue y → HasNeumannExtension R y := by
  intro R a hR ha θ hθ_smooth hθ_pos hθ_end ev hev y hy
  obtain ⟨hy_c2, hy_lp, _, hode, hflux0, hfluxR⟩ := hy
  obtain ⟨L₀, δ₀, C₀, hδ₀, hδ₀R, hC₀_nn, hbound0⟩ :=
    left_neumann_limit hR ha hθ_smooth hθ_pos hθ_end.1 hev hy_c2 hy_lp hode hflux0
  obtain ⟨hθr_sm, hθr_pos, hθr_tend, hyr_c2, hyr_lp, hode_r, hflux_r⟩ :=
    reflection_eigenfunction hR hθ_smooth hθ_pos hθ_end.2 hy_c2 hy_lp hode hfluxR
  obtain ⟨L_R, δ_R, C_R, hδR, hδRR, hCR_nn, hboundR⟩ :=
    left_neumann_limit hR ha hθr_sm hθr_pos hθr_tend hev hyr_c2 hyr_lp hode_r hflux_r
  let Y : ℝ → ℝ := fun t => if t = 0 then L₀ else if t = R then L_R else y t
  have hEqOn : Set.EqOn Y y (Ioo 0 R) := by
    intro t ht
    dsimp [Y]
    rw [if_neg ht.1.ne', if_neg ht.2.ne]
  have hY0 : Y 0 = L₀ := by simp [Y]
  have hYR : Y R = L_R := by simp [Y, hR.ne']
  have hY_bound0 : ∀ t ∈ Icc 0 δ₀, |Y t - Y 0| ≤ C₀ * t ^ 2 := by
    intro t ht
    rw [hY0]
    by_cases ht0 : t = 0
    · subst ht0; simp [hY0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have ht_ltR : t < R := by linarith [ht.2]
      rw [hEqOn ⟨ht_pos, ht_ltR⟩]
      exact hbound0 t ⟨ht_pos, ht.2⟩
  have hY_boundR : ∀ t ∈ Icc (R - δ_R) R, |Y t - Y R| ≤ C_R * (R - t) ^ 2 := by
    intro t ht
    rw [hYR]
    by_cases htR : t = R
    · subst htR; simp [hYR]
    · have ht_ltR : t < R := lt_of_le_of_ne ht.2 htR
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [hEqOn ⟨ht_pos, ht_ltR⟩]
      have hrt : R - t ∈ Ioc 0 δ_R := ⟨by linarith, by linarith [ht.1]⟩
      have hb := hboundR (R - t) hrt
      simpa using hb
  have hderiv0 : HasDerivWithinAt Y 0 (Icc 0 R) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let r := min δ₀ (ε / (C₀ + 1))
    have hr_pos : 0 < r := lt_min hδ₀ (div_pos hε (by positivity))
    refine ⟨r, hr_pos, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero] at hdist ⊢
    have ht_pos : 0 < t := lt_of_le_of_ne ht.1.1 (Ne.symm ht.2)
    have ht_le_δ : t ≤ δ₀ := by
      have : t < r := by rwa [abs_of_pos ht_pos] at hdist
      exact le_of_lt (lt_of_lt_of_le this (min_le_left _ _))
    have ht_lt_ε : t < ε / (C₀ + 1) := by
      have : t < r := by rwa [abs_of_pos ht_pos] at hdist
      exact lt_of_lt_of_le this (min_le_right _ _)
    rw [slope_def_field, sub_zero, abs_div, abs_of_pos ht_pos]
    have hb := hY_bound0 t ⟨ht.1.1, ht_le_δ⟩
    have hdiv : |Y t - Y 0| / t ≤ C₀ * t := by
      rw [div_le_iff₀ ht_pos]
      simpa [sq, mul_assoc] using hb
    have hlt : C₀ * t < ε := by
      have h1 : C₀ * t ≤ C₀ * (ε / (C₀ + 1)) := mul_le_mul_of_nonneg_left ht_lt_ε.le hC₀_nn
      have h2 : C₀ * (ε / (C₀ + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  have hderivR : HasDerivWithinAt Y 0 (Icc 0 R) R := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    let r := min δ_R (ε / (C_R + 1))
    have hr_pos : 0 < r := lt_min hδR (div_pos hε (by positivity))
    refine ⟨r, hr_pos, fun t ht hdist => ?_⟩
    rw [Real.dist_eq, sub_zero]
    rw [Real.dist_eq] at hdist
    have ht_ltR : t < R := lt_of_le_of_ne ht.1.2 ht.2
    have hRt_pos : 0 < R - t := by linarith
    have habs_tR : |t - R| = R - t := by rw [abs_sub_comm, abs_of_pos hRt_pos]
    rw [habs_tR] at hdist
    have ht_ge : R - δ_R ≤ t := by
      have : R - t ≤ δ_R := le_of_lt (lt_of_lt_of_le hdist (min_le_left _ _))
      linarith
    have hRt_lt : R - t < ε / (C_R + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [slope_def_field, abs_div, habs_tR]
    have hb := hY_boundR t ⟨ht_ge, ht.1.2⟩
    have hdiv : |Y t - Y R| / (R - t) ≤ C_R * (R - t) := by
      rw [div_le_iff₀ hRt_pos]
      simpa [sq, mul_assoc] using hb
    have hlt : C_R * (R - t) < ε := by
      have h1 : C_R * (R - t) ≤ C_R * (ε / (C_R + 1)) := mul_le_mul_of_nonneg_left hRt_lt.le hCR_nn
      have h2 : C_R * (ε / (C_R + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith
      linarith
    linarith
  have hcont : ContinuousOn Y (Icc 0 R) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact hderiv0.continuousWithinAt
    · by_cases htR : t = R
      · subst htR; exact hderivR.continuousWithinAt
      · have htO : t ∈ Ioo 0 R := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 htR⟩
        have hy_at : ContinuousAt y t := hy_c2.continuousOn.continuousAt (isOpen_Ioo.mem_nhds htO)
        have hY_at : ContinuousAt Y t := by
          refine hy_at.congr ?_
          filter_upwards [isOpen_Ioo.mem_nhds htO] with s hs
          exact (hEqOn hs).symm
        exact hY_at.continuousWithinAt
  exact ⟨Y, hEqOn, hcont, hderiv0, hderivR⟩

end Mo392003Proof

theorem OMA.solution : type_of% @OMA.S_mo_392003.main :=
  Mo392003Proof.main_proof
