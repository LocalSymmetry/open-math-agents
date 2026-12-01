import OMAStatements.S_mo_474653

-- Proof of pending statement mo-474653 (pull request 130289), verified faithful against
-- MathOverflow 474653: L^p(R^n) subset L^1(R^n) * L^p(R^n) for all n : Nat and 1 <= p < infty,
-- proved via Young's inequality, an L^1 approximate identity, and the Cohen-Hewitt factorization
-- theorem on the Banach algebra L^1(R^n) acting on L^p(R^n).

open MeasureTheory Filter Topology Set BigOperators
open scoped Convolution ENNReal

namespace Mo474653Proof

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev mulCLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
noncomputable abbrev conv {n : ℕ} (g h : V n → ℝ) : V n → ℝ :=
  MeasureTheory.convolution g h mulCLM (volume : Measure (V n))

lemma ennreal_rpow_add_pos (a : ℝ≥0∞) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    a ^ (u + v) = a ^ u * a ^ v := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [ENNReal.zero_rpow_of_pos (add_pos hu hv), ENNReal.zero_rpow_of_pos hu, zero_mul]
  · by_cases hat : a = ⊤
    · subst hat
      rw [ENNReal.top_rpow_of_pos (add_pos hu hv), ENNReal.top_rpow_of_pos hu,
        ENNReal.top_rpow_of_pos hv, ENNReal.top_mul_top]
    · exact ENNReal.rpow_add u v ha0 hat

lemma conv_apply {n : ℕ} (g h : V n → ℝ) (x : V n) :
    conv g h x = ∫ y : V n, g y * h (x - y) ∂volume := by
  simp only [conv, MeasureTheory.convolution_def, mulCLM, ContinuousLinearMap.mul_apply']

-- ============================================================================
-- Part 1: Young's inequality (L^1 * L^p -> L^p) and a.e. integrability
-- ============================================================================

lemma lintegral_conv_rpow_le {n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    {g h : V n → ℝ} (hg : Measurable g) (hh : Measurable h) :
    ∫⁻ x : V n, (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume) ^ r ∂volume ≤
      (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ r * ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume := by
  have hmeas_prod : Measurable (fun p : V n × V n => ‖g p.2‖ₑ * ‖h (p.1 - p.2)‖ₑ ^ r) :=
    (hg.enorm.comp measurable_snd).mul ((hh.comp measurable_sub).enorm.pow_const r)
  have hswap : ∫⁻ x : V n, ∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume ∂volume =
      (∫⁻ y : V n, ‖g y‖ₑ ∂volume) * ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume := by
    rw [MeasureTheory.lintegral_lintegral_swap hmeas_prod.aemeasurable]
    have hinner : ∀ y : V n, ∫⁻ x : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume =
        ‖g y‖ₑ * ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume := fun y => by
      have hm_x : Measurable (fun x : V n => ‖h (x - y)‖ₑ ^ r) :=
        (hh.comp (measurable_id.sub measurable_const)).enorm.pow_const r
      rw [lintegral_const_mul _ hm_x]
      congr 1
      exact MeasureTheory.lintegral_sub_right_eq_self (fun z => ‖h z‖ₑ ^ r) y
    simp_rw [hinner]
    rw [lintegral_mul_const _ hg.enorm]
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · simp only [ENNReal.rpow_one]
    exact le_of_eq (by simpa only [ENNReal.rpow_one] using hswap)
  · let s : ℝ := r / (r - 1)
    have hr_pos : 0 < r := lt_trans zero_lt_one hr_gt
    have hs_pos : 0 < s := div_pos hr_pos (sub_pos.mpr hr_gt)
    have hrs : r.HolderConjugate s := by
      rw [Real.holderConjugate_iff]
      refine ⟨hr_gt, ?_⟩
      dsimp only [s]
      have hne1 : r ≠ 0 := hr_pos.ne'
      have hne2 : r - 1 ≠ 0 := (sub_pos.mpr hr_gt).ne'
      field_simp [hne1, hne2]
      ring
    have hpt : ∀ x : V n,
        (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume) ^ r ≤
          (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) *
          (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s) := by
      intro x
      have hsplit : ∀ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ =
          (‖g y‖ₑ ^ (1 / r) * ‖h (x - y)‖ₑ) * (‖g y‖ₑ ^ (1 / s)) := by
        intro y
        rw [mul_right_comm, ← ennreal_rpow_add_pos ‖g y‖ₑ (by positivity) (by positivity)]
        have hsum : 1 / r + 1 / s = 1 := by
          simpa only [one_div] using hrs.inv_add_inv_eq_one
        rw [hsum, ENNReal.rpow_one]
      have hm1 : Measurable (fun y : V n => ‖g y‖ₑ ^ (1 / r) * ‖h (x - y)‖ₑ) :=
        (hg.enorm.pow_const (1 / r)).mul (hh.comp (measurable_const.sub measurable_id)).enorm
      have hm2 : Measurable (fun y : V n => ‖g y‖ₑ ^ (1 / s)) := hg.enorm.pow_const (1 / s)
      have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure (V n)) hrs
        hm1.aemeasurable hm2.aemeasurable
      have h1 : ∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume ≤
          (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) ^ (1 / r) *
          (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (1 / s) := by
        calc ∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume
            = ∫⁻ y : V n, ((fun y => ‖g y‖ₑ ^ (1 / r) * ‖h (x - y)‖ₑ) * (fun y => ‖g y‖ₑ ^ (1 / s))) y ∂volume := by
              congr 1; ext y; exact hsplit y
          _ ≤ (∫⁻ y : V n, (‖g y‖ₑ ^ (1 / r) * ‖h (x - y)‖ₑ) ^ r ∂volume) ^ (1 / r) *
              (∫⁻ y : V n, (‖g y‖ₑ ^ (1 / s)) ^ s ∂volume) ^ (1 / s) := hhol
          _ = (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) ^ (1 / r) *
              (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (1 / s) := by
              congr 2
              · congr 1; ext y
                rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul,
                  one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one]
              · congr 1; ext y
                rw [← ENNReal.rpow_mul, one_div_mul_cancel hs_pos.ne', ENNReal.rpow_one]
      calc (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume) ^ r
          ≤ ((∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) ^ (1 / r) *
              (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (1 / s)) ^ r :=
            ENNReal.rpow_le_rpow h1 hr_pos.le
        _ = (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) *
              (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s) := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hr_pos.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
              one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one, one_div_mul_eq_div]
    calc ∫⁻ x : V n, (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ∂volume) ^ r ∂volume
        ≤ ∫⁻ x : V n, (∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume) *
            (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s) ∂volume := lintegral_mono hpt
      _ = (∫⁻ x : V n, ∫⁻ y : V n, ‖g y‖ₑ * ‖h (x - y)‖ₑ ^ r ∂volume ∂volume) *
            (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s) := by
          rw [lintegral_mul_const _ (Measurable.lintegral_prod_right hmeas_prod)]
      _ = ((∫⁻ y : V n, ‖g y‖ₑ ∂volume) * ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume) *
            (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s) := by rw [hswap]
      _ = ((∫⁻ y : V n, ‖g y‖ₑ ∂volume) * (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ (r / s)) *
            ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume := by ring
      _ = (∫⁻ y : V n, ‖g y‖ₑ ∂volume) ^ r * ∫⁻ z : V n, ‖h z‖ₑ ^ r ∂volume := by
          congr 1
          have hexp : (1 : ℝ) + r / s = r := by
            dsimp only [s]
            have hne1 : r ≠ 0 := hr_pos.ne'
            have hne2 : r - 1 ≠ 0 := (sub_pos.mpr hr_gt).ne'
            field_simp [hne1, hne2]
            ring
          conv_rhs => rw [← hexp, ennreal_rpow_add_pos _ zero_lt_one (by positivity), ENNReal.rpow_one]

lemma eLpNorm_conv_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : V n → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    eLpNorm (conv g h) p volume ≤ eLpNorm g 1 volume * eLpNorm h p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  let g' : V n → ℝ := hg.aestronglyMeasurable.mk g
  let h' : V n → ℝ := hh.aestronglyMeasurable.mk h
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hh_ae : h =ᵐ[volume] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hconv_eq : conv g h = conv g' h' := MeasureTheory.convolution_congr mulCLM hg_ae hh_ae
  rw [hconv_eq, ← eLpNorm_congr_ae hg_ae.symm, ← eLpNorm_congr_ae hh_ae.symm]
  have hr : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hptop hp1
    simpa using this
  have hr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop,
    eLpNorm_one_eq_lintegral_enorm,
    eLpNorm_eq_lintegral_rpow_enorm hp0 hptop]
  have hpt : ∀ x : V n, ‖conv g' h' x‖ₑ ^ p.toReal ≤ (∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume) ^ p.toReal := by
    intro x
    refine ENNReal.rpow_le_rpow ?_ hr_pos.le
    rw [conv_apply]
    calc ‖∫ y : V n, g' y * h' (x - y) ∂volume‖ₑ
        ≤ ∫⁻ y : V n, ‖g' y * h' (x - y)‖ₑ ∂volume := enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume := by
          congr 1; ext y; exact enorm_mul _ _
  calc (∫⁻ x : V n, ‖conv g' h' x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (∫⁻ x : V n, (∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono hpt) (by positivity)
    _ ≤ ((∫⁻ y : V n, ‖g' y‖ₑ ∂volume) ^ p.toReal * ∫⁻ z : V n, ‖h' z‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_conv_rpow_le hr hg'_meas hh'_meas) (by positivity)
    _ = (∫⁻ y : V n, ‖g' y‖ₑ ∂volume) * (∫⁻ z : V n, ‖h' z‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]

lemma conv_memLp {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : V n → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    MemLp (conv g h) p volume := by
  let g' : V n → ℝ := hg.aestronglyMeasurable.mk g
  let h' : V n → ℝ := hh.aestronglyMeasurable.mk h
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hconv_eq : conv g h = conv g' h' :=
    MeasureTheory.convolution_congr mulCLM hg.aestronglyMeasurable.ae_eq_mk hh.aestronglyMeasurable.ae_eq_mk
  have hasm : AEStronglyMeasurable (conv g h) volume := by
    rw [hconv_eq]
    have hfun : conv g' h' = fun x : V n => ∫ y : V n, (fun p : V n × V n => g' p.2 * h' (p.1 - p.2)) (x, y) ∂volume := by
      ext x; exact conv_apply g' h' x
    rw [hfun]
    have hprod_meas : Measurable (fun p : V n × V n => g' p.2 * h' (p.1 - p.2)) :=
      (hg'_meas.comp measurable_snd).mul (hh'_meas.comp measurable_sub)
    exact hprod_meas.aestronglyMeasurable.integral_prod_right'
  refine ⟨hasm, ?_⟩
  exact lt_of_le_of_lt (eLpNorm_conv_le hp1 hptop hg hh) (ENNReal.mul_lt_top hg.eLpNorm_lt_top hh.eLpNorm_lt_top)

lemma ae_integrable_conv_kernel {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : V n → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    ∀ᵐ x : V n ∂volume, Integrable (fun y : V n => g y * h (x - y)) volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  let g' : V n → ℝ := hg.aestronglyMeasurable.mk g
  let h' : V n → ℝ := hh.aestronglyMeasurable.mk h
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh'_meas : Measurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_ae : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hh_ae : h =ᵐ[volume] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  have hg'_lt : ∫⁻ y : V n, ‖g' y‖ₑ ∂volume < ⊤ := by
    have := hg.eLpNorm_lt_top
    rw [eLpNorm_congr_ae hg_ae, eLpNorm_one_eq_lintegral_enorm] at this
    exact this
  have hh'_lt : ∫⁻ z : V n, ‖h' z‖ₑ ^ p.toReal ∂volume < ⊤ := by
    have := hh.eLpNorm_lt_top
    rw [eLpNorm_congr_ae hh_ae, eLpNorm_eq_lintegral_rpow_enorm hp0 hptop] at this
    have hpow := ENNReal.rpow_lt_top_of_nonneg hr_pos.le this.ne
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
  have hfin_int : ∫⁻ x : V n, (∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume) ^ p.toReal ∂volume < ⊤ :=
    lt_of_le_of_lt (lintegral_conv_rpow_le hr hg'_meas hh'_meas)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le hg'_lt.ne) hh'_lt)
  have hae_fin : ∀ᵐ x : V n ∂volume, (∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume) ^ p.toReal < ⊤ :=
    ae_lt_top (Measurable.pow_const (Measurable.lintegral_prod_right
      ((hg'_meas.enorm.comp measurable_snd).mul ((hh'_meas.comp measurable_sub).enorm))) p.toReal) hfin_int.ne
  filter_upwards [hae_fin] with x hx
  have hx' : ∫⁻ y : V n, ‖g' y * h' (x - y)‖ₑ ∂volume < ⊤ := by
    have hlt : ∫⁻ y : V n, ‖g' y‖ₑ * ‖h' (x - y)‖ₑ ∂volume < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hx
      exact lt_irrefl ⊤ hx
    simpa only [enorm_mul] using hlt
  have hint' : Integrable (fun y : V n => g' y * h' (x - y)) volume :=
    ⟨(hg'_meas.mul (hh'_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable, hx'⟩
  have hsub_ae : (fun y : V n => h' (x - y)) =ᵐ[volume] fun y : V n => h (x - y) := by
    have hmp : MeasurePreserving (fun y : V n => -(y - x)) volume volume :=
      (Measure.measurePreserving_neg (volume : Measure (V n))).comp
        (MeasureTheory.measurePreserving_sub_right (volume : Measure (V n)) x)
    have hcomp : (fun y : V n => h' (-(y - x))) =ᵐ[volume] fun y : V n => h (-(y - x)) :=
      hmp.quasiMeasurePreserving.ae_eq_comp hh_ae.symm
    simpa only [neg_sub] using hcomp
  refine hint'.congr ?_
  filter_upwards [hg_ae.symm, hsub_ae] with y hy1 hy2
  rw [hy1, hy2]

-- ============================================================================
-- Part 2: Convolution algebra on Lp spaces
-- ============================================================================

noncomputable abbrev L1 (n : ℕ) := MeasureTheory.Lp ℝ 1 (volume : Measure (V n))
noncomputable abbrev LpS (n : ℕ) (p : ℝ≥0∞) := MeasureTheory.Lp ℝ p (volume : Measure (V n))

noncomputable def convLp {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : L1 n) (h : LpS n p) : LpS n p :=
  (conv_memLp hp1 hptop (Lp.memLp g) (Lp.memLp h)).toLp (conv g h)

noncomputable def convL1 {n : ℕ} (g₁ g₂ : L1 n) : L1 n :=
  convLp le_rfl (by norm_num) g₁ g₂

lemma convLp_coeFn {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : L1 n) (h : LpS n p) :
    (convLp hp1 hptop g h : V n → ℝ) =ᵐ[volume] conv g h :=
  MemLp.coeFn_toLp _

lemma norm_convLp_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (g : L1 n) (h : LpS n p) :
    ‖convLp hp1 hptop g h‖ ≤ ‖g‖ * ‖h‖ := by
  rw [Lp.norm_def, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp g).eLpNorm_lt_top.ne (Lp.memLp h).eLpNorm_lt_top.ne) ?_
  rw [eLpNorm_congr_ae (convLp_coeFn hp1 hptop g h)]
  exact eLpNorm_conv_le hp1 hptop (Lp.memLp g) (Lp.memLp h)

lemma convLp_zero_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (h : LpS n p) :
    convLp hp1 hptop 0 h = 0 := by
  apply Lp.ext
  filter_upwards [convLp_coeFn hp1 hptop 0 h, Lp.coeFn_zero ℝ p (volume : Measure (V n))] with x hx1 hx2
  rw [hx1, hx2]
  have hz : conv (0 : L1 n) h = conv (fun _ : V n => (0 : ℝ)) h :=
    MeasureTheory.convolution_congr mulCLM (Lp.coeFn_zero ℝ 1 volume) EventuallyEq.rfl
  rw [hz, conv_apply]
  simp

lemma convLp_zero_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (g : L1 n) :
    convLp hp1 hptop g 0 = 0 := by
  apply Lp.ext
  filter_upwards [convLp_coeFn hp1 hptop g 0, Lp.coeFn_zero ℝ p (volume : Measure (V n))] with x hx1 hx2
  rw [hx1, hx2]
  have hz : conv g (0 : LpS n p) = conv g (fun _ : V n => (0 : ℝ)) :=
    MeasureTheory.convolution_congr mulCLM EventuallyEq.rfl (Lp.coeFn_zero ℝ p volume)
  rw [hz, conv_apply]
  simp

lemma convLp_add_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g₁ g₂ : L1 n) (h : LpS n p) :
    convLp hp1 hptop (g₁ + g₂) h = convLp hp1 hptop g₁ h + convLp hp1 hptop g₂ h := by
  apply Lp.ext
  have hae1 := ae_integrable_conv_kernel hp1 hptop (Lp.memLp g₁) (Lp.memLp h)
  have hae2 := ae_integrable_conv_kernel hp1 hptop (Lp.memLp g₂) (Lp.memLp h)
  have hcongr : conv (g₁ + g₂ : L1 n) h = conv (fun y => (g₁ : V n → ℝ) y + (g₂ : V n → ℝ) y) h :=
    MeasureTheory.convolution_congr mulCLM (Lp.coeFn_add g₁ g₂) EventuallyEq.rfl
  filter_upwards [convLp_coeFn hp1 hptop (g₁ + g₂) h,
    Lp.coeFn_add (convLp hp1 hptop g₁ h) (convLp hp1 hptop g₂ h),
    convLp_coeFn hp1 hptop g₁ h, convLp_coeFn hp1 hptop g₂ h, hae1, hae2]
    with x hx hxadd hx1 hx2 hi1 hi2
  rw [hx, hcongr, hxadd, Pi.add_apply, hx1, hx2, conv_apply, conv_apply, conv_apply]
  simp_rw [add_mul]
  exact integral_add hi1 hi2

lemma convLp_add_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : L1 n) (h₁ h₂ : LpS n p) :
    convLp hp1 hptop g (h₁ + h₂) = convLp hp1 hptop g h₁ + convLp hp1 hptop g h₂ := by
  apply Lp.ext
  have hae1 := ae_integrable_conv_kernel hp1 hptop (Lp.memLp g) (Lp.memLp h₁)
  have hae2 := ae_integrable_conv_kernel hp1 hptop (Lp.memLp g) (Lp.memLp h₂)
  have hcongr : conv g (h₁ + h₂ : LpS n p) = conv g (fun y => (h₁ : V n → ℝ) y + (h₂ : V n → ℝ) y) :=
    MeasureTheory.convolution_congr mulCLM EventuallyEq.rfl (Lp.coeFn_add h₁ h₂)
  filter_upwards [convLp_coeFn hp1 hptop g (h₁ + h₂),
    Lp.coeFn_add (convLp hp1 hptop g h₁) (convLp hp1 hptop g h₂),
    convLp_coeFn hp1 hptop g h₁, convLp_coeFn hp1 hptop g h₂, hae1, hae2]
    with x hx hxadd hx1 hx2 hi1 hi2
  rw [hx, hcongr, hxadd, Pi.add_apply, hx1, hx2, conv_apply, conv_apply, conv_apply]
  simp_rw [mul_add]
  exact integral_add hi1 hi2

lemma convLp_sub_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g₁ g₂ : L1 n) (h : LpS n p) :
    convLp hp1 hptop (g₁ - g₂) h = convLp hp1 hptop g₁ h - convLp hp1 hptop g₂ h := by
  have := convLp_add_left hp1 hptop (g₁ - g₂) g₂ h
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma convLp_sub_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : L1 n) (h₁ h₂ : LpS n p) :
    convLp hp1 hptop g (h₁ - h₂) = convLp hp1 hptop g h₁ - convLp hp1 hptop g h₂ := by
  have := convLp_add_right hp1 hptop g (h₁ - h₂) h₂
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma convLp_smul_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : ℝ) (g : L1 n) (h : LpS n p) :
    convLp hp1 hptop (c • g) h = c • convLp hp1 hptop g h := by
  apply Lp.ext
  have hcongr : conv (c • g : L1 n) h = conv (fun y => c * (g : V n → ℝ) y) h :=
    MeasureTheory.convolution_congr mulCLM (Lp.coeFn_smul c g) EventuallyEq.rfl
  filter_upwards [convLp_coeFn hp1 hptop (c • g) h, Lp.coeFn_smul c (convLp hp1 hptop g h),
    convLp_coeFn hp1 hptop g h] with x hx hxsm hx1
  rw [hx, hcongr, hxsm, Pi.smul_apply, smul_eq_mul, hx1, conv_apply, conv_apply]
  simp_rw [mul_assoc]
  exact integral_const_mul c _

lemma convLp_smul_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : ℝ) (g : L1 n) (h : LpS n p) :
    convLp hp1 hptop g (c • h) = c • convLp hp1 hptop g h := by
  apply Lp.ext
  have hcongr : conv g (c • h : LpS n p) = conv g (fun y => c * (h : V n → ℝ) y) :=
    MeasureTheory.convolution_congr mulCLM EventuallyEq.rfl (Lp.coeFn_smul c h)
  filter_upwards [convLp_coeFn hp1 hptop g (c • h), Lp.coeFn_smul c (convLp hp1 hptop g h),
    convLp_coeFn hp1 hptop g h] with x hx hxsm hx1
  rw [hx, hcongr, hxsm, Pi.smul_apply, smul_eq_mul, hx1, conv_apply, conv_apply]
  simp_rw [mul_left_comm _ c]
  exact integral_const_mul c _

lemma convL1_comm {n : ℕ} (g₁ g₂ : L1 n) : convL1 g₁ g₂ = convL1 g₂ g₁ := by
  apply Lp.ext
  filter_upwards [convLp_coeFn le_rfl (by norm_num) g₁ g₂,
    convLp_coeFn le_rfl (by norm_num) g₂ g₁] with x hx1 hx2
  dsimp only [convL1]
  rw [hx1, hx2, conv, MeasureTheory.convolution_eq_swap]
  simp only [mulCLM, ContinuousLinearMap.mul_apply', conv_apply]
  congr 1; ext t; ring

lemma convLp_assoc {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g₁ g₂ : L1 n) (h : LpS n p) :
    convLp hp1 hptop (convL1 g₁ g₂) h = convLp hp1 hptop g₁ (convLp hp1 hptop g₂ h) := by
  apply Lp.ext
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hr
  let a1 : V n → ℝ := (Lp.memLp g₁).aestronglyMeasurable.mk g₁
  let a2 : V n → ℝ := (Lp.memLp g₂).aestronglyMeasurable.mk g₂
  let bh : V n → ℝ := (Lp.memLp h).aestronglyMeasurable.mk h
  have ha1_m : Measurable a1 := (Lp.memLp g₁).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ha2_m : Measurable a2 := (Lp.memLp g₂).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hbh_m : Measurable bh := (Lp.memLp h).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have ha1_ae : (g₁ : V n → ℝ) =ᵐ[volume] a1 := (Lp.memLp g₁).aestronglyMeasurable.ae_eq_mk
  have ha2_ae : (g₂ : V n → ℝ) =ᵐ[volume] a2 := (Lp.memLp g₂).aestronglyMeasurable.ae_eq_mk
  have hbh_ae : (h : V n → ℝ) =ᵐ[volume] bh := (Lp.memLp h).aestronglyMeasurable.ae_eq_mk
  have hlhs_eq : conv (convL1 g₁ g₂) h = conv (conv a1 a2) bh := by
    have h12 : (convL1 g₁ g₂ : V n → ℝ) =ᵐ[volume] conv a1 a2 :=
      (convLp_coeFn le_rfl (by norm_num) g₁ g₂).trans
        (EventuallyEq.of_eq (MeasureTheory.convolution_congr mulCLM ha1_ae ha2_ae))
    exact MeasureTheory.convolution_congr mulCLM h12 hbh_ae
  have hrhs_eq : conv g₁ (convLp hp1 hptop g₂ h) = conv a1 (conv a2 bh) := by
    have h2h : (convLp hp1 hptop g₂ h : V n → ℝ) =ᵐ[volume] conv a2 bh :=
      (convLp_coeFn hp1 hptop g₂ h).trans
        (EventuallyEq.of_eq (MeasureTheory.convolution_congr mulCLM ha2_ae hbh_ae))
    exact MeasureTheory.convolution_congr mulCLM ha1_ae h2h
  -- Prove a.e. product integrability for Fubini on (y, z) ↦ a1 y * a2 z * bh (x - y - z)
  have hF_fin : ∀ᵐ x : V n ∂volume,
      ∫⁻ y : V n, ∫⁻ z : V n, ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ ∂volume ∂volume < ⊤ := by
    have habs1_lt : ∫⁻ y : V n, ‖a1 y‖ₑ ∂volume < ⊤ := by
      have := (Lp.memLp g₁).eLpNorm_lt_top
      rw [eLpNorm_congr_ae ha1_ae, eLpNorm_one_eq_lintegral_enorm] at this
      exact this
    have habs2_lt : ∫⁻ z : V n, ‖a2 z‖ₑ ∂volume < ⊤ := by
      have := (Lp.memLp g₂).eLpNorm_lt_top
      rw [eLpNorm_congr_ae ha2_ae, eLpNorm_one_eq_lintegral_enorm] at this
      exact this
    have hbh_lt : ∫⁻ z : V n, ‖bh z‖ₑ ^ p.toReal ∂volume < ⊤ := by
      have := (Lp.memLp h).eLpNorm_lt_top
      rw [eLpNorm_congr_ae hbh_ae, eLpNorm_eq_lintegral_rpow_enorm hp0 hptop] at this
      have hpow := ENNReal.rpow_lt_top_of_nonneg hr_pos.le this.ne
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
    -- Let psi(u) = (∫⁻ z, ‖a2 z‖ₑ * ‖bh (u - z)‖ₑ). By lintegral_conv_rpow_le, ∫⁻ u, psi(u)^r < ⊤.
    let psi : V n → ℝ≥0∞ := fun u => ∫⁻ z : V n, ‖a2 z‖ₑ * ‖bh (u - z)‖ₑ ∂volume
    have hpsi_m : Measurable psi :=
      Measurable.lintegral_prod_right ((ha2_m.enorm.comp measurable_snd).mul ((hbh_m.comp measurable_sub).enorm))
    have hpsi_lt : ∫⁻ u : V n, psi u ^ p.toReal ∂volume < ⊤ :=
      lt_of_le_of_lt (lintegral_conv_rpow_le hr ha2_m hbh_m)
        (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le habs2_lt.ne) hbh_lt)
    -- Apply Holder/Tonelli to a1 and psi!
    have houter : ∫⁻ x : V n, (∫⁻ y : V n, ‖a1 y‖ₑ * psi (x - y) ∂volume) ^ p.toReal ∂volume < ⊤ := by
      -- Since psi is finite a.e., use psiR u = (psi u).toReal
      have hpsi_ae_lt : ∀ᵐ u : V n ∂volume, psi u < ⊤ := by
        have h1 := ae_lt_top (hpsi_m.pow_const p.toReal) hpsi_lt.ne
        filter_upwards [h1] with u hu
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hu
        exact lt_irrefl ⊤ hu
      let psiR : V n → ℝ := fun u => (psi u).toReal
      have hpsiR_m : Measurable psiR := hpsi_m.ennreal_toReal
      have hpsiR_ae : ∀ᵐ u : V n ∂volume, ‖psiR u‖ₑ = psi u := by
        filter_upwards [hpsi_ae_lt] with u hu
        rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hu.ne]
      have hpsiR_lt : ∫⁻ u : V n, ‖psiR u‖ₑ ^ p.toReal ∂volume < ⊤ := by
        have : ∫⁻ u : V n, ‖psiR u‖ₑ ^ p.toReal ∂volume = ∫⁻ u : V n, psi u ^ p.toReal ∂volume := by
          refine lintegral_congr_ae ?_
          filter_upwards [hpsiR_ae] with u hu; rw [hu]
        rw [this]; exact hpsi_lt
      have hbound := lintegral_conv_rpow_le hr ha1_m hpsiR_m
      have hfinR : ∫⁻ x : V n, (∫⁻ y : V n, ‖a1 y‖ₑ * ‖psiR (x - y)‖ₑ ∂volume) ^ p.toReal ∂volume < ⊤ :=
        lt_of_le_of_lt hbound (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hr_pos.le habs1_lt.ne) hpsiR_lt)
      have heq_int : ∫⁻ x : V n, (∫⁻ y : V n, ‖a1 y‖ₑ * psi (x - y) ∂volume) ^ p.toReal ∂volume =
          ∫⁻ x : V n, (∫⁻ y : V n, ‖a1 y‖ₑ * ‖psiR (x - y)‖ₑ ∂volume) ^ p.toReal ∂volume := by
        refine lintegral_congr fun x => ?_
        congr 1
        refine lintegral_congr_ae ?_
        have hmp : MeasurePreserving (fun y : V n => -(y - x)) volume volume :=
          (Measure.measurePreserving_neg (volume : Measure (V n))).comp
            (MeasureTheory.measurePreserving_sub_right (volume : Measure (V n)) x)
        have hcomp : ∀ᵐ y : V n ∂volume, ‖psiR (-(y - x))‖ₑ = psi (-(y - x)) :=
          hmp.quasiMeasurePreserving.ae_eq_comp hpsiR_ae
        filter_upwards [hcomp] with y hy
        simp only [neg_sub] at hy
        rw [hy]
      rw [heq_int]; exact hfinR
    have houter_ae : ∀ᵐ x : V n ∂volume, (∫⁻ y : V n, ‖a1 y‖ₑ * psi (x - y) ∂volume) ^ p.toReal < ⊤ :=
      ae_lt_top (Measurable.pow_const (Measurable.lintegral_prod_right
        ((ha1_m.enorm.comp measurable_snd).mul (hpsi_m.comp measurable_sub))) p.toReal) houter.ne
    filter_upwards [houter_ae] with x hx
    have hx_lt : ∫⁻ y : V n, ‖a1 y‖ₑ * psi (x - y) ∂volume < ⊤ := by
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hr_pos] at hx
      exact lt_irrefl ⊤ hx
    have hrew : ∀ y : V n, ‖a1 y‖ₑ * psi (x - y) =
        ∫⁻ z : V n, ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ ∂volume := fun y => by
      dsimp only [psi]
      have hm_z : Measurable (fun z : V n => ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ) :=
        ha2_m.enorm.mul (hbh_m.comp (measurable_const.sub measurable_id)).enorm
      rw [← lintegral_const_mul _ hm_z]
      congr 1; ext z; ring
    simp_rw [← hrew]
    exact hx_lt
  filter_upwards [convLp_coeFn hp1 hptop (convL1 g₁ g₂) h,
    convLp_coeFn hp1 hptop g₁ (convLp hp1 hptop g₂ h), hF_fin] with x hxl hxr hfinx
  rw [hxl, hxr, hlhs_eq, hrhs_eq, conv_apply, conv_apply]
  have hprod_int : Integrable (Function.uncurry fun y z : V n => a1 y * a2 z * bh (x - y - z)) (volume.prod volume) := by
    have hm : Measurable (Function.uncurry fun y z : V n => a1 y * a2 z * bh (x - y - z)) :=
      ((ha1_m.comp measurable_fst).mul (ha2_m.comp measurable_snd)).mul
        (hbh_m.comp ((measurable_const.sub measurable_fst).sub measurable_snd))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, MeasureTheory.lintegral_prod _ hm.enorm.aemeasurable]
    simp only [Function.uncurry_apply_pair]
    have hEq : ∫⁻ y : V n, ∫⁻ z : V n, ‖a1 y * a2 z * bh (x - y - z)‖ₑ ∂volume ∂volume =
        ∫⁻ y : V n, ∫⁻ z : V n, ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ ∂volume ∂volume := by
      congr 1; ext y; congr 1; ext z; simp only [enorm_mul]
    rw [hEq]
    exact hfinx
  -- Compute RHS = ∫ y, ∫ z, a1 y * a2 z * bh (x - y - z)
  have hrhs_val : ∫ y : V n, a1 y * conv a2 bh (x - y) ∂volume =
      ∫ y : V n, ∫ z : V n, a1 y * a2 z * bh (x - y - z) ∂volume ∂volume := by
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [conv_apply, ← integral_const_mul]
    congr 1; ext z; ring
  -- Compute LHS = ∫ u, (∫ y, a1 y * a2 (u - y)) * bh (x - u)
  -- Swap via u = y + z: ∫ y, ∫ u, a1 y * a2 (u - y) * bh (x - u) = ∫ y, ∫ z, a1 y * a2 z * bh (x - y - z)
  have hprod_int2 : Integrable (Function.uncurry fun u y : V n => a1 y * a2 (u - y) * bh (x - u)) (volume.prod volume) := by
    have hm : Measurable (Function.uncurry fun u y : V n => a1 y * a2 (u - y) * bh (x - u)) :=
      ((ha1_m.comp measurable_snd).mul (ha2_m.comp (measurable_fst.sub measurable_snd))).mul
        (hbh_m.comp (measurable_const.sub measurable_fst))
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, MeasureTheory.lintegral_prod_symm _ hm.enorm.aemeasurable]
    simp only [Function.uncurry_apply_pair]
    have hEq : ∫⁻ y : V n, ∫⁻ u : V n, ‖a1 y * a2 (u - y) * bh (x - u)‖ₑ ∂volume ∂volume =
        ∫⁻ y : V n, ∫⁻ z : V n, ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ ∂volume ∂volume := by
      congr 1; ext y
      have h1 : (fun u : V n => ‖a1 y * a2 (u - y) * bh (x - u)‖ₑ) =
          fun u : V n => (fun z : V n => ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ) (u - y) := by
        ext u; dsimp only; simp only [enorm_mul, show x - y - (u - y) = x - u by abel]
      rw [h1]
      exact MeasureTheory.lintegral_sub_right_eq_self
        (fun z : V n => ‖a1 y‖ₑ * ‖a2 z‖ₑ * ‖bh (x - y - z)‖ₑ) y
    rw [hEq]
    exact hfinx
  have hlhs_val : ∫ u : V n, conv a1 a2 u * bh (x - u) ∂volume =
      ∫ y : V n, ∫ z : V n, a1 y * a2 z * bh (x - y - z) ∂volume ∂volume := by
    calc ∫ u : V n, conv a1 a2 u * bh (x - u) ∂volume
        = ∫ u : V n, ∫ y : V n, a1 y * a2 (u - y) * bh (x - u) ∂volume ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun u => ?_)
          dsimp only
          rw [conv_apply, ← integral_mul_const]
      _ = ∫ y : V n, ∫ u : V n, a1 y * a2 (u - y) * bh (x - u) ∂volume ∂volume :=
          MeasureTheory.integral_integral_swap hprod_int2
      _ = ∫ y : V n, ∫ z : V n, a1 y * a2 z * bh (x - y - z) ∂volume ∂volume := by
          refine integral_congr_ae (ae_of_all _ fun y => ?_)
          dsimp only
          have h1 : (fun u : V n => a1 y * a2 (u - y) * bh (x - u)) =
              fun u : V n => (fun z : V n => a1 y * a2 z * bh (x - y - z)) (u - y) := by
            ext u; dsimp only; rw [show x - y - (u - y) = x - u by abel]
          rw [h1]
          exact MeasureTheory.integral_sub_right_eq_self
            (fun z : V n => a1 y * a2 z * bh (x - y - z)) y
  rw [hlhs_val, hrhs_val]

-- ============================================================================
-- Part 3: Approximate identity in L^1(R^n)
-- ============================================================================

noncomputable def rad (k : ℕ) : ℝ := (1 : ℝ) / ((k : ℝ) + 1)

lemma rad_pos (k : ℕ) : 0 < rad k := by unfold rad; positivity

lemma rad_le_one (k : ℕ) : rad k ≤ 1 := by
  unfold rad
  rw [div_le_one (by positivity)]
  linarith

noncomputable def ballVol (n k : ℕ) : ℝ := (volume (Metric.ball (0 : V n) (rad k))).toReal

lemma ballVol_pos (n k : ℕ) : 0 < ballVol n k := by
  unfold ballVol
  have hpos : 0 < volume (Metric.ball (0 : V n) (rad k)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (rad_pos k)⟩
  have hlt : volume (Metric.ball (0 : V n) (rad k)) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

noncomputable def ekRaw (n k : ℕ) (x : V n) : ℝ :=
  (Metric.ball (0 : V n) (rad k)).indicator (fun _ => (ballVol n k)⁻¹) x

lemma ekRaw_nonneg (n k : ℕ) (x : V n) : 0 ≤ ekRaw n k x := by
  unfold ekRaw
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (ballVol_pos n k).le) x

lemma ekRaw_measurable (n k : ℕ) : Measurable (ekRaw n k) :=
  measurable_const.indicator measurableSet_ball

lemma ekRaw_integral_eq_one (n k : ℕ) : ∫ y : V n, ekRaw n k y ∂volume = 1 := by
  unfold ekRaw
  rw [MeasureTheory.integral_indicator_const _ measurableSet_ball, smul_eq_mul, Measure.real]
  exact mul_inv_cancel₀ (ballVol_pos n k).ne'

lemma ekRaw_eLpNorm_one (n k : ℕ) : eLpNorm (ekRaw n k) 1 (volume : Measure (V n)) = 1 := by
  rw [eLpNorm_one_eq_lintegral_enorm]
  have hEq : (fun y : V n => ‖ekRaw n k y‖ₑ) =
      (Metric.ball (0 : V n) (rad k)).indicator (fun _ => ENNReal.ofReal (ballVol n k)⁻¹) := by
    ext y
    by_cases hy : y ∈ Metric.ball (0 : V n) (rad k)
    · simp only [ekRaw, Set.indicator_of_mem hy, Real.enorm_eq_ofReal (inv_nonneg.mpr (ballVol_pos n k).le)]
    · simp only [ekRaw, Set.indicator_of_notMem hy, enorm_zero]
  rw [hEq, MeasureTheory.lintegral_indicator_const measurableSet_ball]
  have hlt : volume (Metric.ball (0 : V n) (rad k)) ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  rw [← ENNReal.ofReal_toReal hlt, ← ENNReal.ofReal_mul (inv_nonneg.mpr (ballVol_pos n k).le)]
  change ENNReal.ofReal ((ballVol n k)⁻¹ * ballVol n k) = 1
  rw [inv_mul_cancel₀ (ballVol_pos n k).ne', ENNReal.ofReal_one]

lemma ekRaw_memLp (n k : ℕ) : MemLp (ekRaw n k) 1 (volume : Measure (V n)) := by
  refine ⟨(ekRaw_measurable n k).aestronglyMeasurable, ?_⟩
  rw [ekRaw_eLpNorm_one]
  exact ENNReal.one_lt_top

noncomputable def ek (n k : ℕ) : L1 n := (ekRaw_memLp n k).toLp (ekRaw n k)

lemma norm_ek (n k : ℕ) : ‖ek n k‖ = 1 := by
  rw [Lp.norm_def, ek, eLpNorm_congr_ae (MemLp.coeFn_toLp (ekRaw_memLp n k)), ekRaw_eLpNorm_one]
  simp

lemma tendsto_convLp_ek_of_continuous_compact {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {φ : V n → ℝ} (hφc : Continuous φ) (hφs : HasCompactSupport φ) (hφm : MemLp φ p volume) :
    Tendsto (fun k : ℕ => ‖convLp hp1 hptop (ek n k) (hφm.toLp φ) - hφm.toLp φ‖) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp1)
  have hr_pos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one (by simpa using ENNReal.toReal_mono hptop hp1)
  -- Find R >= 1 such that tsupport φ ⊆ ball 0 R
  have hbdd : Bornology.IsBounded (tsupport φ) := hφs.isCompact.isBounded
  obtain ⟨R₀, hR₀⟩ := hbdd.subset_ball (0 : V n)
  let R : ℝ := max R₀ 1
  have hR_sub : tsupport φ ⊆ Metric.ball (0 : V n) R :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))
  -- Volume of ball 0 (R + 2)
  let B : Set (V n) := Metric.ball (0 : V n) (R + 2)
  have hB_lt : volume B < ⊤ := Metric.isBounded_ball.measure_lt_top
  let M : ℝ := (volume B).toReal ^ (1 / p.toReal) + 1
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  let η : ℝ := (ε / 2) / M
  have hη_pos : 0 < η := div_pos (half_pos hε) hM_pos
  have huc : UniformContinuous φ := hφs.uniformContinuous_of_continuous hφc
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc η hη_pos
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / δ)
  refine ⟨K, fun k hk => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have hrk_lt : rad k < δ := by
    unfold rad
    rw [div_lt_iff₀ (by positivity)]
    have h1 : 1 / δ < (k : ℝ) + 1 := by
      have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have h2 := (div_lt_iff₀ hδ_pos).mp h1
    linarith
  -- Pointwise bound on |conv (ekRaw n k) φ x - φ x|
  have hpt : ∀ x : V n, |conv (ekRaw n k) φ x - φ x| ≤ B.indicator (fun _ => η) x := by
    intro x
    have hsub_eq : conv (ekRaw n k) φ x - φ x = ∫ y : V n, ekRaw n k y * (φ (x - y) - φ x) ∂volume := by
      rw [conv_apply]
      have hint1 : Integrable (fun y : V n => ekRaw n k y * φ (x - y)) volume := by
        obtain ⟨Cφ, hCφ⟩ := hφs.exists_bound_of_continuous hφc
        refine ((memLp_one_iff_integrable.mp (ekRaw_memLp n k)).norm.const_mul Cφ).mono' ?_ (ae_of_all _ fun y => ?_)
        · exact ((ekRaw_measurable n k).mul (hφc.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        · rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hCφ (x - y)) (norm_nonneg _)
      have hint2 : Integrable (fun y : V n => ekRaw n k y * φ x) volume :=
        (memLp_one_iff_integrable.mp (ekRaw_memLp n k)).mul_const (φ x)
      have hconst : ∫ y : V n, ekRaw n k y * φ x ∂volume = φ x := by
        rw [integral_mul_const, ekRaw_integral_eq_one, one_mul]
      conv_lhs => rw [← hconst]
      rw [← integral_sub hint1 hint2]
      congr 1; ext y; ring
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB, hsub_eq]
      have hle1 : |∫ y : V n, ekRaw n k y * (φ (x - y) - φ x) ∂volume| ≤
          ∫ y : V n, |ekRaw n k y * (φ (x - y) - φ x)| ∂volume :=
        abs_integral_le_integral_abs
      have hle2 : ∫ y : V n, |ekRaw n k y * (φ (x - y) - φ x)| ∂volume ≤
          ∫ y : V n, ekRaw n k y * η ∂volume := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          ((memLp_one_iff_integrable.mp (ekRaw_memLp n k)).mul_const η) (ae_of_all _ fun y => ?_)
        dsimp only
        rw [abs_mul, abs_of_nonneg (ekRaw_nonneg n k y)]
        by_cases hy : y ∈ Metric.ball (0 : V n) (rad k)
        · refine mul_le_mul_of_nonneg_left ?_ (ekRaw_nonneg n k y)
          have hdist : dist (x - y) x < δ := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact lt_trans (by simpa [Metric.mem_ball, dist_eq_norm] using hy) hrk_lt
          exact le_of_lt (by simpa [Real.dist_eq] using hδ hdist)
        · simp [ekRaw, Set.indicator_of_notMem hy]
      rw [integral_mul_const, ekRaw_integral_eq_one, one_mul] at hle2
      exact hle1.trans hle2
    · rw [Set.indicator_of_notMem hxB, hsub_eq]
      have hx_ge : R + 2 ≤ ‖x‖ := by
        simpa only [B, Metric.mem_ball, dist_zero_right, not_lt] using hxB
      have hφx : φ x = 0 := by
        by_contra hne
        have hmem : x ∈ Metric.ball (0 : V n) R := hR_sub (subset_tsupport φ hne)
        simp only [Metric.mem_ball, dist_zero_right] at hmem
        linarith
      have hzero : (fun y : V n => ekRaw n k y * (φ (x - y) - φ x)) = fun _ => 0 := by
        ext y
        by_cases hy : y ∈ Metric.ball (0 : V n) (rad k)
        · have hy_lt : ‖y‖ < 1 := lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_zero_right] using hy) (rad_le_one k)
          have hxy_ge : R < ‖x - y‖ := by
            have := norm_sub_norm_le x y
            linarith
          have hφxy : φ (x - y) = 0 := by
            by_contra hne
            have hmem : x - y ∈ Metric.ball (0 : V n) R := hR_sub (subset_tsupport φ hne)
            simp only [Metric.mem_ball, dist_zero_right] at hmem
            linarith
          rw [hφxy, hφx, sub_self, mul_zero]
        · simp [ekRaw, Set.indicator_of_notMem hy]
      rw [hzero, integral_zero, abs_zero]
  -- Convert pointwise bound to L^p norm bound
  have hae_diff : ((convLp hp1 hptop (ek n k) (hφm.toLp φ) - hφm.toLp φ : LpS n p) : V n → ℝ) =ᵐ[volume]
      fun x => conv (ekRaw n k) φ x - φ x := by
    have hcc : conv (ek n k) (hφm.toLp φ) = conv (ekRaw n k) φ :=
      MeasureTheory.convolution_congr mulCLM (MemLp.coeFn_toLp (ekRaw_memLp n k)) (MemLp.coeFn_toLp hφm)
    filter_upwards [Lp.coeFn_sub (convLp hp1 hptop (ek n k) (hφm.toLp φ)) (hφm.toLp φ),
      convLp_coeFn hp1 hptop (ek n k) (hφm.toLp φ), MemLp.coeFn_toLp hφm] with x hsub hconv hφe
    rw [hsub, Pi.sub_apply, hconv, hcc, hφe]
  have heLp_le : eLpNorm (fun x => conv (ekRaw n k) φ x - φ x) p volume ≤
      ENNReal.ofReal (η * (volume B).toReal ^ (1 / p.toReal)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm hp0 hptop]
    have hle_lint : ∫⁻ x : V n, ‖conv (ekRaw n k) φ x - φ x‖ₑ ^ p.toReal ∂volume ≤
        ENNReal.ofReal η ^ p.toReal * volume B := by
      calc ∫⁻ x : V n, ‖conv (ekRaw n k) φ x - φ x‖ₑ ^ p.toReal ∂volume
          ≤ ∫⁻ x : V n, (B.indicator (fun _ => ENNReal.ofReal η ^ p.toReal)) x ∂volume := by
            refine lintegral_mono fun x => ?_
            have hx := hpt x
            by_cases hxB : x ∈ B
            · rw [Set.indicator_of_mem hxB]
              rw [Set.indicator_of_mem hxB] at hx
              refine ENNReal.rpow_le_rpow ?_ hr_pos.le
              rw [Real.enorm_eq_ofReal_abs]
              exact ENNReal.ofReal_le_ofReal hx
            · rw [Set.indicator_of_notMem hxB]
              rw [Set.indicator_of_notMem hxB] at hx
              have h0 : conv (ekRaw n k) φ x - φ x = 0 := abs_nonpos_iff.mp hx
              rw [h0, enorm_zero, ENNReal.zero_rpow_of_pos hr_pos]
        _ = ENNReal.ofReal η ^ p.toReal * volume B :=
            MeasureTheory.lintegral_indicator_const measurableSet_ball _
    calc (∫⁻ x : V n, ‖conv (ekRaw n k) φ x - φ x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
        ≤ (ENNReal.ofReal η ^ p.toReal * volume B) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hle_lint (by positivity)
      _ = ENNReal.ofReal η * (volume B) ^ (1 / p.toReal) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal (η * (volume B).toReal ^ (1 / p.toReal)) := by
          conv_lhs => rw [← ENNReal.ofReal_toReal hB_lt.ne]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
            ← ENNReal.ofReal_mul hη_pos.le]
  have hnorm_le : ‖convLp hp1 hptop (ek n k) (hφm.toLp φ) - hφm.toLp φ‖ ≤ η * (volume B).toReal ^ (1 / p.toReal) := by
    rw [Lp.norm_def, eLpNorm_congr_ae hae_diff]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hη_lt : η * (volume B).toReal ^ (1 / p.toReal) < ε := by
    dsimp only [η]
    have hle : (volume B).toReal ^ (1 / p.toReal) < M := by dsimp only [M]; linarith
    have h1 : (ε / 2) / M * (volume B).toReal ^ (1 / p.toReal) < (ε / 2) / M * M :=
      mul_lt_mul_of_pos_left hle (div_pos (half_pos hε) hM_pos)
    rw [div_mul_cancel₀ _ hM_pos.ne'] at h1
    linarith
  exact lt_of_le_of_lt hnorm_le hη_lt

lemma tendsto_convLp_ek {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) (h : LpS n p) :
    Tendsto (fun k : ℕ => convLp hp1 hptop (ek n k) h) atTop (nhds h) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : ENNReal.ofReal (ε / 3) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith
  obtain ⟨φ, hφs, hφdist, hφc, hφm⟩ :=
    (Lp.memLp h).exists_hasCompactSupport_eLpNorm_sub_le hptop hε3
  let φLp : LpS n p := hφm.toLp φ
  have hdist_hφ : ‖h - φLp‖ ≤ ε / 3 := by
    rw [Lp.norm_def]
    have hae : ((h - φLp : LpS n p) : V n → ℝ) =ᵐ[volume] (h : V n → ℝ) - φ := by
      filter_upwards [Lp.coeFn_sub h φLp, MemLp.coeFn_toLp hφm] with x hx1 hx2
      rw [hx1, Pi.sub_apply, Pi.sub_apply, hx2]
    rw [eLpNorm_congr_ae hae]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hφdist
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  have ht := tendsto_convLp_ek_of_continuous_compact hp1 hptop hφc hφs hφm
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨K, hK⟩ := ht (ε / 3) (by linarith)
  refine ⟨K, fun k hk => ?_⟩
  rw [dist_eq_norm]
  have hdecomp : convLp hp1 hptop (ek n k) h - h =
      convLp hp1 hptop (ek n k) (h - φLp) + (convLp hp1 hptop (ek n k) φLp - φLp) + (φLp - h) := by
    rw [convLp_sub_right]; abel
  rw [hdecomp]
  have h1 : ‖convLp hp1 hptop (ek n k) (h - φLp)‖ ≤ ε / 3 := by
    have := norm_convLp_le hp1 hptop (ek n k) (h - φLp)
    rw [norm_ek, one_mul] at this
    exact this.trans hdist_hφ
  have h2 : ‖convLp hp1 hptop (ek n k) φLp - φLp‖ < ε / 3 := by
    have := hK k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
  have h3 : ‖φLp - h‖ ≤ ε / 3 := by rw [norm_sub_rev]; exact hdist_hφ
  calc ‖convLp hp1 hptop (ek n k) (h - φLp) + (convLp hp1 hptop (ek n k) φLp - φLp) + (φLp - h)‖
      ≤ ‖convLp hp1 hptop (ek n k) (h - φLp) + (convLp hp1 hptop (ek n k) φLp - φLp)‖ + ‖φLp - h‖ :=
        norm_add_le _ _
    _ ≤ ‖convLp hp1 hptop (ek n k) (h - φLp)‖ + ‖convLp hp1 hptop (ek n k) φLp - φLp‖ + ‖φLp - h‖ := by
        linarith [norm_add_le (convLp hp1 hptop (ek n k) (h - φLp)) (convLp hp1 hptop (ek n k) φLp - φLp)]
    _ < ε := by linarith

-- ============================================================================
-- Part 4: Unitization of L^1(R^n), Neumann series, and Cohen-Hewitt
-- ============================================================================

abbrev U (n : ℕ) := ℝ × L1 n

noncomputable def uOne (n : ℕ) : U n := (1, 0)

noncomputable def uMul {n : ℕ} (x y : U n) : U n :=
  (x.1 * y.1, x.1 • y.2 + y.1 • x.2 + convL1 x.2 y.2)

noncomputable def uNorm {n : ℕ} (x : U n) : ℝ := |x.1| + ‖x.2‖

noncomputable def uAct {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (u : U n) (x : LpS n p) : LpS n p :=
  u.1 • x + convLp hp1 hptop u.2 x

lemma uNorm_nonneg {n : ℕ} (x : U n) : 0 ≤ uNorm x := add_nonneg (abs_nonneg _) (norm_nonneg _)

lemma uNorm_add_le {n : ℕ} (x y : U n) : uNorm (x + y) ≤ uNorm x + uNorm y := by
  dsimp only [uNorm, Prod.fst_add, Prod.snd_add]
  linarith [abs_add_le x.1 y.1, norm_add_le x.2 y.2]

lemma uNorm_smul {n : ℕ} (c : ℝ) (x : U n) : uNorm (c • x) = |c| * uNorm x := by
  dsimp only [uNorm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [abs_mul, norm_smul, Real.norm_eq_abs, mul_add]

lemma uNorm_mul_le {n : ℕ} (x y : U n) : uNorm (uMul x y) ≤ uNorm x * uNorm y := by
  dsimp only [uNorm, uMul]
  have h1 : ‖x.1 • y.2 + y.1 • x.2 + convL1 x.2 y.2‖ ≤
      |x.1| * ‖y.2‖ + |y.1| * ‖x.2‖ + ‖x.2‖ * ‖y.2‖ := by
    have ha := norm_add_le (x.1 • y.2 + y.1 • x.2) (convL1 x.2 y.2)
    have hb := norm_add_le (x.1 • y.2) (y.1 • x.2)
    have hc : ‖convL1 x.2 y.2‖ ≤ ‖x.2‖ * ‖y.2‖ :=
      norm_convLp_le (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) x.2 y.2
    rw [norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs] at hb
    linarith
  rw [abs_mul]
  nlinarith [abs_nonneg x.1, abs_nonneg y.1, norm_nonneg x.2, norm_nonneg y.2]

lemma uMul_one_left {n : ℕ} (x : U n) : uMul (uOne n) x = x := by
  ext <;> simp [uMul, uOne, convL1, convLp_zero_left]

lemma uMul_one_right {n : ℕ} (x : U n) : uMul x (uOne n) = x := by
  ext <;> simp [uMul, uOne, convL1, convLp_zero_right]

lemma uMul_add_left {n : ℕ} (x y z : U n) : uMul (x + y) z = uMul x z + uMul y z := by
  apply Prod.ext
  · dsimp only [uMul, Prod.fst_add]; ring
  · dsimp only [uMul, Prod.fst_add, Prod.snd_add]
    rw [add_smul, smul_add, convL1, convLp_add_left]
    change _ = (x.1 • z.2 + z.1 • x.2 + convL1 x.2 z.2) + (y.1 • z.2 + z.1 • y.2 + convL1 y.2 z.2)
    dsimp only [convL1]
    abel

lemma uMul_add_right {n : ℕ} (x y z : U n) : uMul x (y + z) = uMul x y + uMul x z := by
  apply Prod.ext
  · dsimp only [uMul, Prod.fst_add]; ring
  · dsimp only [uMul, Prod.fst_add, Prod.snd_add]
    rw [smul_add, add_smul, convL1, convLp_add_right]
    change _ = (x.1 • y.2 + y.1 • x.2 + convL1 x.2 y.2) + (x.1 • z.2 + z.1 • x.2 + convL1 x.2 z.2)
    dsimp only [convL1]
    abel

lemma uMul_sub_left {n : ℕ} (x y z : U n) : uMul (x - y) z = uMul x z - uMul y z := by
  have := uMul_add_left (x - y) y z
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma uMul_sub_right {n : ℕ} (x y z : U n) : uMul x (y - z) = uMul x y - uMul x z := by
  have := uMul_add_right x (y - z) z
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma uMul_smul_left {n : ℕ} (c : ℝ) (x y : U n) : uMul (c • x) y = c • uMul x y := by
  apply Prod.ext
  · dsimp only [uMul, Prod.smul_fst, smul_eq_mul]; ring
  · dsimp only [uMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [mul_smul, smul_comm y.1 c x.2, convL1, convLp_smul_left]
    simp only [smul_add, convL1]

lemma uMul_smul_right {n : ℕ} (c : ℝ) (x y : U n) : uMul x (c • y) = c • uMul x y := by
  apply Prod.ext
  · dsimp only [uMul, Prod.smul_fst, smul_eq_mul]; ring
  · dsimp only [uMul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [smul_comm x.1 c y.2, mul_smul, convL1, convLp_smul_right]
    simp only [smul_add, convL1]

lemma uMul_assoc {n : ℕ} (x y z : U n) : uMul (uMul x y) z = uMul x (uMul y z) := by
  apply Prod.ext
  · dsimp only [uMul]; ring
  · dsimp only [uMul]
    have hassoc : convLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num)
        (convLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) x.2 y.2) z.2 =
        convLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) x.2
        (convLp (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) y.2 z.2) :=
      convLp_assoc le_rfl (by norm_num) x.2 y.2 z.2
    simp only [convL1, convLp_add_left, convLp_add_right, convLp_smul_left, convLp_smul_right,
      smul_add, mul_smul, smul_comm x.1 y.1, smul_comm x.1 z.1, smul_comm y.1 z.1]
    rw [hassoc]
    abel

lemma uAct_one {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (x : LpS n p) :
    uAct hp1 hptop (uOne n) x = x := by
  simp [uAct, uOne, convLp_zero_left]

lemma uAct_mul {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (u v : U n) (x : LpS n p) :
    uAct hp1 hptop (uMul u v) x = uAct hp1 hptop u (uAct hp1 hptop v x) := by
  dsimp only [uAct, uMul]
  simp only [convLp_add_left, convLp_add_right, convLp_smul_left, convLp_smul_right,
    smul_add, mul_smul, smul_comm u.1 v.1]
  rw [convLp_assoc]
  abel

lemma uAct_add_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (u v : U n) (x : LpS n p) :
    uAct hp1 hptop (u + v) x = uAct hp1 hptop u x + uAct hp1 hptop v x := by
  dsimp only [uAct, Prod.fst_add, Prod.snd_add]
  rw [add_smul, convLp_add_left]; abel

lemma uAct_sub_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (u v : U n) (x : LpS n p) :
    uAct hp1 hptop (u - v) x = uAct hp1 hptop u x - uAct hp1 hptop v x := by
  have := uAct_add_left hp1 hptop (u - v) v x
  rw [sub_add_cancel] at this
  exact eq_sub_of_add_eq this.symm

lemma norm_uAct_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤) (u : U n) (x : LpS n p) :
    ‖uAct hp1 hptop u x‖ ≤ uNorm u * ‖x‖ := by
  dsimp only [uAct, uNorm]
  have h1 := norm_add_le (u.1 • x) (convLp hp1 hptop u.2 x)
  have h2 := norm_convLp_le hp1 hptop u.2 x
  rw [norm_smul, Real.norm_eq_abs] at h1
  nlinarith

-- Neumann series in U n for uNorm w <= 3/4
noncomputable def uPow {n : ℕ} (w : U n) : ℕ → U n
  | 0 => uOne n
  | m + 1 => uMul w (uPow w m)

lemma uPow_comm {n : ℕ} (w : U n) (m : ℕ) : uMul w (uPow w m) = uMul (uPow w m) w := by
  induction m with
  | zero => simp [uPow, uMul_one_left, uMul_one_right]
  | succ m ih =>
    dsimp only [uPow]
    rw [uMul_assoc, ← ih]

lemma uNorm_uPow_le {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) (m : ℕ) :
    uNorm (uPow w m) ≤ (3 / 4 : ℝ) ^ m := by
  induction m with
  | zero => simp [uPow, uNorm, uOne]
  | succ m ih =>
    dsimp only [uPow]
    calc uNorm (uMul w (uPow w m)) ≤ uNorm w * uNorm (uPow w m) := uNorm_mul_le _ _
      _ ≤ (3 / 4) * (3 / 4) ^ m := mul_le_mul hw ih (uNorm_nonneg _) (by norm_num)
      _ = (3 / 4) ^ (m + 1) := by rw [pow_succ']

lemma summable_uPow_fst {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) :
    Summable (fun m : ℕ => (uPow w m).1) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => (3 / 4 : ℝ) ^ m)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun m => ?_
  have h := uNorm_uPow_le hw m
  dsimp only [uNorm] at h
  rw [Real.norm_eq_abs]
  linarith [norm_nonneg (uPow w m).2]

lemma summable_uPow_snd {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) :
    Summable (fun m : ℕ => (uPow w m).2) := by
  refine Summable.of_norm_bounded (g := fun m : ℕ => (3 / 4 : ℝ) ^ m)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun m => ?_
  have h := uNorm_uPow_le hw m
  dsimp only [uNorm] at h
  linarith [abs_nonneg (uPow w m).1]

noncomputable def uNeumann {n : ℕ} (w : U n) : U n :=
  (∑' m : ℕ, (uPow w m).1, ∑' m : ℕ, (uPow w m).2)

lemma uNorm_uNeumann_le {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) :
    uNorm (uNeumann w) ≤ 4 := by
  have hsum : ∑' m : ℕ, (3 / 4 : ℝ) ^ m = 4 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
  have h1 : ∀ N : ℕ, uNorm (∑ m ∈ Finset.range N, uPow w m) ≤ 4 := by
    intro N
    have htri : ∀ s : Finset ℕ, uNorm (∑ m ∈ s, uPow w m) ≤ ∑ m ∈ s, uNorm (uPow w m) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [uNorm]
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (uNorm_add_le _ _).trans (by linarith)
    calc uNorm (∑ m ∈ Finset.range N, uPow w m)
        ≤ ∑ m ∈ Finset.range N, uNorm (uPow w m) := htri _
      _ ≤ ∑ m ∈ Finset.range N, (3 / 4 : ℝ) ^ m := Finset.sum_le_sum fun m _ => uNorm_uPow_le hw m
      _ ≤ ∑' m : ℕ, (3 / 4 : ℝ) ^ m :=
          (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
      _ = 4 := hsum
  have ht1 : Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, uPow w m).1) atTop (nhds (uNeumann w).1) := by
    simpa [uNeumann, Prod.fst_sum] using (summable_uPow_fst hw).hasSum.tendsto_sum_nat
  have ht2 : Tendsto (fun N : ℕ => (∑ m ∈ Finset.range N, uPow w m).2) atTop (nhds (uNeumann w).2) := by
    simpa [uNeumann, Prod.snd_sum] using (summable_uPow_snd hw).hasSum.tendsto_sum_nat
  have htnorm : Tendsto (fun N : ℕ => uNorm (∑ m ∈ Finset.range N, uPow w m)) atTop (nhds (uNorm (uNeumann w))) :=
    (ht1.abs).add (ht2.norm)
  exact le_of_tendsto htnorm (Eventually.of_forall h1)

lemma uMul_uNeumann_right {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) :
    uMul (uOne n - w) (uNeumann w) = uOne n := by
  -- Show partial sum S N satisfies uMul (uOne n - w) (S N) = uOne n - uPow w N -> uOne n
  let S : ℕ → U n := fun N => ∑ m ∈ Finset.range N, uPow w m
  have htele : ∀ N : ℕ, uMul (uOne n - w) (S N) = uOne n - uPow w N := by
    intro N
    induction N with
    | zero =>
      simp only [S, Finset.range_zero, Finset.sum_empty, uPow, sub_self]
      ext <;> simp [uMul, convL1, convLp_zero_right]
    | succ N ih =>
      have hS : S (N + 1) = S N + uPow w N := Finset.sum_range_succ _ N
      rw [hS, uMul_add_right, ih, uMul_sub_left, uMul_one_left]
      change (uOne n - uPow w N) + (uPow w N - uPow w (N + 1)) = uOne n - uPow w (N + 1)
      abel
  have htS1 : Tendsto (fun N => (S N).1) atTop (nhds (uNeumann w).1) := by
    simpa [S, uNeumann, Prod.fst_sum] using (summable_uPow_fst hw).hasSum.tendsto_sum_nat
  have htS2 : Tendsto (fun N => (S N).2) atTop (nhds (uNeumann w).2) := by
    simpa [S, uNeumann, Prod.snd_sum] using (summable_uPow_snd hw).hasSum.tendsto_sum_nat
  -- Continuity of uMul (uOne n - w) on components
  have ht_lhs1 : Tendsto (fun N => (uMul (uOne n - w) (S N)).1) atTop (nhds (uMul (uOne n - w) (uNeumann w)).1) :=
    tendsto_const_nhds.mul htS1
  have ht_lhs2 : Tendsto (fun N => (uMul (uOne n - w) (S N)).2) atTop (nhds (uMul (uOne n - w) (uNeumann w)).2) := by
    dsimp only [uMul]
    refine ((tendsto_const_nhds.smul htS2).add (htS1.smul tendsto_const_nhds)).add ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at htS2
    obtain ⟨K, hK⟩ := htS2 (ε / (‖(uOne n - w).2‖ + 1)) (div_pos hε (by positivity))
    refine ⟨K, fun N hN => ?_⟩
    simp only [dist_eq_norm, convL1]
    rw [← convLp_sub_right]
    have h1 := norm_convLp_le (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) (uOne n - w).2 ((S N).2 - (uNeumann w).2)
    have h2 : ‖(S N).2 - (uNeumann w).2‖ < ε / (‖(uOne n - w).2‖ + 1) := by
      simpa [dist_eq_norm] using hK N hN
    have h3 : ‖(uOne n - w).2‖ * (ε / (‖(uOne n - w).2‖ + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg (uOne n - w).2]
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _))) h3
  have ht_pow1 : Tendsto (fun N => (uPow w N).1) atTop (nhds 0) :=
    (summable_uPow_fst hw).tendsto_atTop_zero
  have ht_pow2 : Tendsto (fun N => (uPow w N).2) atTop (nhds 0) :=
    (summable_uPow_snd hw).tendsto_atTop_zero
  have ht_rhs1 : Tendsto (fun N => (uMul (uOne n - w) (S N)).1) atTop (nhds (uOne n).1) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub ht_pow1
  have ht_rhs2 : Tendsto (fun N => (uMul (uOne n - w) (S N)).2) atTop (nhds (uOne n).2) := by
    simp_rw [htele]
    simpa using tendsto_const_nhds.sub ht_pow2
  exact Prod.ext (tendsto_nhds_unique ht_lhs1 ht_rhs1) (tendsto_nhds_unique ht_lhs2 ht_rhs2)

lemma uMul_uNeumann_left {n : ℕ} {w : U n} (hw : uNorm w ≤ 3 / 4) :
    uMul (uNeumann w) (uOne n - w) = uOne n := by
  -- Since uMul is commutative on U n (because convL1 is commutative!), this follows immediately!
  have hcomm : ∀ x y : U n, uMul x y = uMul y x := fun x y => by
    apply Prod.ext
    · dsimp only [uMul]; ring
    · dsimp only [uMul]; rw [convL1_comm]; abel
  rw [hcomm]
  exact uMul_uNeumann_right hw

-- Recursive state for Cohen-Hewitt
structure CHState (n : ℕ) (k : ℕ) where
  b : U n
  bInv : U n
  hb1 : b.1 = (3 / 4 : ℝ) ^ k
  hmul_r : uMul b bInv = uOne n
  hmul_l : uMul bInv b = uOne n

noncomputable def chInit (n : ℕ) : CHState n 0 :=
  ⟨uOne n, uOne n, by simp [uOne], uMul_one_left _, uMul_one_left _⟩

lemma chStep_exists {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : LpS n p) {k : ℕ} (st : CHState n k) :
    ∃ st' : CHState n (k + 1),
      ‖st'.b.2 - st.b.2‖ ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k ∧
      ‖uAct hp1 hptop st'.bInv fLp - uAct hp1 hptop st.bInv fLp‖ ≤ (1 / 2 : ℝ) ^ k := by
  let r : L1 n := st.bInv.2
  let hk : LpS n p := uAct hp1 hptop st.bInv fLp
  have hbInv1 : st.bInv.1 * (3 / 4 : ℝ) ^ k = 1 := by
    have := congrArg Prod.fst st.hmul_l
    dsimp only [uMul, uOne] at this
    rwa [st.hb1] at this
  have hlim_r : Tendsto (fun j => ‖r - convL1 r (ek n j)‖) atTop (nhds 0) := by
    have ht := tendsto_convLp_ek (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) r
    have ht' : Tendsto (fun j => r - convL1 r (ek n j)) atTop (nhds 0) := by
      simp_rw [convL1_comm r]
      dsimp only [convL1]
      simpa only [sub_self] using (tendsto_const_nhds (x := r)).sub ht
    simpa only [norm_zero] using ht'.norm
  have hlim_h : Tendsto (fun j => ‖hk - convLp hp1 hptop (ek n j) hk‖) atTop (nhds 0) := by
    have ht := tendsto_convLp_ek hp1 hptop hk
    have ht' : Tendsto (fun j => hk - convLp hp1 hptop (ek n j) hk) atTop (nhds 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := hk)).sub ht
    simpa only [norm_zero] using ht'.norm
  have hε1 : (0 : ℝ) < (1 / 2 : ℝ) ^ k / (2 * (‖hk‖ + 1)) := by positivity
  have hε2 : (0 : ℝ) < (1 / 2 : ℝ) ^ k / 2 := by positivity
  have hev1 : ∀ᶠ j in atTop, ‖r - convL1 r (ek n j)‖ < min 1 ((1 / 2 : ℝ) ^ k / (2 * (‖hk‖ + 1))) := by
    have := (Metric.tendsto_atTop.mp hlim_r) (min 1 ((1 / 2 : ℝ) ^ k / (2 * (‖hk‖ + 1)))) (lt_min zero_lt_one hε1)
    obtain ⟨J, hJ⟩ := this
    exact eventually_atTop.mpr ⟨J, fun j hj => by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ j hj⟩
  have hev2 : ∀ᶠ j in atTop, ‖hk - convLp hp1 hptop (ek n j) hk‖ < (1 / 2 : ℝ) ^ k / 2 := by
    have := (Metric.tendsto_atTop.mp hlim_h) ((1 / 2 : ℝ) ^ k / 2) hε2
    obtain ⟨J, hJ⟩ := this
    exact eventually_atTop.mpr ⟨J, fun j hj => by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hJ j hj⟩
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  let e : L1 n := ek n j
  let w : U n := ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) • uMul st.bInv (1, -e)
  have hw_eq : w = (1 / 4 : ℝ) • ((1 : ℝ), -e + (3 / 4 : ℝ) ^ k • (r - convL1 r e)) := by
    apply Prod.ext
    · dsimp only [w, uMul, Prod.smul_fst, smul_eq_mul]
      rw [mul_one, mul_assoc, mul_comm ((3 / 4 : ℝ) ^ k), hbInv1, mul_one]
    · dsimp only [w, uMul, Prod.smul_snd]
      rw [one_smul]
      have hneg : convL1 r (-e) = -convL1 r e := by
        have := convLp_smul_right (le_rfl : (1 : ℝ≥0∞) ≤ 1) (by norm_num) (-1 : ℝ) r e
        simpa [convL1] using this
      rw [hneg, mul_smul]
      congr 1
      rw [smul_add, smul_add, smul_smul, mul_comm ((3 / 4 : ℝ) ^ k), hbInv1, one_smul, smul_sub, smul_neg]
      dsimp only [r]
      abel
  have hw_norm : uNorm w ≤ 3 / 4 := by
    rw [hw_eq, uNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    dsimp only [uNorm]
    rw [abs_of_pos zero_lt_one]
    have htri := norm_add_le (-e) ((3 / 4 : ℝ) ^ k • (r - convL1 r e))
    rw [norm_neg, norm_ek, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri
    have h34_le : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hr_le : ‖r - convL1 r e‖ ≤ 1 := le_trans hj1.le (min_le_left _ _)
    have hprod : (3 / 4 : ℝ) ^ k * ‖r - convL1 r e‖ ≤ 1 := by nlinarith [norm_nonneg (r - convL1 r e)]
    linarith
  let b' : U n := uMul st.b (uOne n - w)
  let bInv' : U n := uMul (uNeumann w) st.bInv
  have hb'_eq : b' = st.b - ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) • (1, -e) := by
    dsimp only [b']
    rw [uMul_sub_right, uMul_one_right]
    congr 1
    dsimp only [w]
    rw [uMul_smul_right, ← uMul_assoc, st.hmul_r, uMul_one_left]
  have hb'1 : b'.1 = (3 / 4 : ℝ) ^ (k + 1) := by
    rw [hb'_eq]
    dsimp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
    rw [st.hb1, pow_succ]
    ring
  have hmul_r' : uMul b' bInv' = uOne n := by
    dsimp only [b', bInv']
    rw [uMul_assoc, ← uMul_assoc (uOne n - w), uMul_uNeumann_right hw_norm, uMul_one_left, st.hmul_r]
  have hmul_l' : uMul bInv' b' = uOne n := by
    dsimp only [b', bInv']
    rw [uMul_assoc, ← uMul_assoc st.bInv st.b, st.hmul_l, uMul_one_left, uMul_uNeumann_left hw_norm]
  refine ⟨⟨b', bInv', hb'1, hmul_r', hmul_l'⟩, ?_, ?_⟩
  · have hdiff2 : b'.2 - st.b.2 = ((1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k) • e := by
      rw [hb'_eq]
      dsimp only [Prod.snd_sub, Prod.smul_snd]
      rw [smul_neg]
      abel
    rw [hdiff2, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), norm_ek, mul_one]
  · -- Bound ‖uAct bInv' fLp - hk‖
    have hdiff_h : uAct hp1 hptop bInv' fLp - hk = uAct hp1 hptop (uNeumann w) (uAct hp1 hptop w hk) := by
      have h1 : uAct hp1 hptop bInv' fLp = uAct hp1 hptop (uNeumann w) hk := by
        dsimp only [bInv', hk]
        exact uAct_mul hp1 hptop (uNeumann w) st.bInv fLp
      have h2 : uAct hp1 hptop (uNeumann w) (uAct hp1 hptop (uOne n - w) hk) = hk := by
        rw [← uAct_mul, uMul_uNeumann_left hw_norm, uAct_one]
      have h3 : uAct hp1 hptop (uNeumann w) hk - uAct hp1 hptop (uNeumann w) (uAct hp1 hptop w hk) = hk := by
        have := h2
        rw [uAct_sub_left, uAct_one] at this
        have hlin : ∀ a b : LpS n p,
            uAct hp1 hptop (uNeumann w) (a - b) = uAct hp1 hptop (uNeumann w) a - uAct hp1 hptop (uNeumann w) b := by
          intro a b; dsimp only [uAct]; rw [smul_sub, convLp_sub_right]; abel
        rwa [hlin] at this
      rw [h1, sub_eq_iff_eq_add, add_comm, ← sub_eq_iff_eq_add]
      exact h3
    rw [hdiff_h]
    have hact_w : uAct hp1 hptop w hk =
        (1 / 4 : ℝ) • ((hk - convLp hp1 hptop e hk) + (3 / 4 : ℝ) ^ k • convLp hp1 hptop (r - convL1 r e) hk) := by
      rw [hw_eq]
      dsimp only [uAct, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [mul_one, convLp_smul_left, convLp_add_left, convLp_smul_left]
      have hneg : convLp hp1 hptop (-e) hk = -convLp hp1 hptop e hk := by
        have := convLp_smul_left hp1 hptop (-1 : ℝ) e hk
        simpa using this
      rw [hneg]
      simp only [smul_add, smul_sub, smul_neg]
      abel
    have hwhk_norm : ‖uAct hp1 hptop w hk‖ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by
      rw [hact_w, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have htri := norm_add_le (hk - convLp hp1 hptop e hk) ((3 / 4 : ℝ) ^ k • convLp hp1 hptop (r - convL1 r e) hk)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at htri
      have h34_le : (3 / 4 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hconv_le := norm_convLp_le hp1 hptop (r - convL1 r e) hk
      have hr_lt : ‖r - convL1 r e‖ < (1 / 2 : ℝ) ^ k / (2 * (‖hk‖ + 1)) := lt_of_lt_of_le hj1 (min_le_right _ _)
      have hterm2 : (3 / 4 : ℝ) ^ k * ‖convLp hp1 hptop (r - convL1 r e) hk‖ ≤ (1 / 2 : ℝ) ^ k / 2 := by
        have hpos_den : 0 < 2 * (‖hk‖ + 1) := by positivity
        have h1 : ‖r - convL1 r e‖ * ‖hk‖ ≤ (1 / 2 : ℝ) ^ k / 2 := by
          have ha : ‖r - convL1 r e‖ * (2 * (‖hk‖ + 1)) ≤ (1 / 2 : ℝ) ^ k :=
            ((lt_div_iff₀ hpos_den).mp hr_lt).le
          have hnn_r : 0 ≤ ‖r - convL1 r e‖ := norm_nonneg _
          have hb : 2 * (‖r - convL1 r e‖ * ‖hk‖) ≤ ‖r - convL1 r e‖ * (2 * (‖hk‖ + 1)) := by
            have : ‖r - convL1 r e‖ * (2 * (‖hk‖ + 1)) = 2 * (‖r - convL1 r e‖ * ‖hk‖) + 2 * ‖r - convL1 r e‖ := by ring
            linarith
          linarith
        calc (3 / 4 : ℝ) ^ k * ‖convLp hp1 hptop (r - convL1 r e) hk‖
            ≤ 1 * (‖r - convL1 r e‖ * ‖hk‖) :=
              mul_le_mul h34_le hconv_le (norm_nonneg _) zero_le_one
          _ = ‖r - convL1 r e‖ * ‖hk‖ := one_mul _
          _ ≤ (1 / 2 : ℝ) ^ k / 2 := h1
      have hj2' : ‖hk - convLp hp1 hptop e hk‖ ≤ (1 / 2 : ℝ) ^ k / 2 := hj2.le
      calc ‖hk - convLp hp1 hptop e hk + (3 / 4 : ℝ) ^ k • convLp hp1 hptop (r - convL1 r e) hk‖
          ≤ ‖hk - convLp hp1 hptop e hk‖ + (3 / 4 : ℝ) ^ k * ‖convLp hp1 hptop (r - convL1 r e) hk‖ := htri
        _ ≤ (1 / 2 : ℝ) ^ k / 2 + (1 / 2 : ℝ) ^ k / 2 := add_le_add hj2' hterm2
        _ = (1 / 2 : ℝ) ^ k := add_halves _
    calc ‖uAct hp1 hptop (uNeumann w) (uAct hp1 hptop w hk)‖
        ≤ uNorm (uNeumann w) * ‖uAct hp1 hptop w hk‖ := norm_uAct_le hp1 hptop _ _
      _ ≤ 4 * ((1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul (uNorm_uNeumann_le hw_norm) hwhk_norm (norm_nonneg _) (by norm_num)
      _ = (1 / 2 : ℝ) ^ k := by ring

theorem cohen_hewitt_Lp {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : LpS n p) : ∃ (gLp : L1 n) (hLp : LpS n p), fLp = convLp hp1 hptop gLp hLp := by
  let step : ∀ k, CHState n k → CHState n (k + 1) :=
    fun _ st => Classical.choose (chStep_exists hp1 hptop fLp st)
  have hstep : ∀ k (st : CHState n k),
      ‖(step k st).b.2 - st.b.2‖ ≤ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ k ∧
      ‖uAct hp1 hptop (step k st).bInv fLp - uAct hp1 hptop st.bInv fLp‖ ≤ (1 / 2 : ℝ) ^ k :=
    fun _ st => Classical.choose_spec (chStep_exists hp1 hptop fLp st)
  let seq : ∀ k : ℕ, CHState n k := Nat.rec (chInit n) step
  let gSeq : ℕ → L1 n := fun k => (seq k).b.2
  let hSeq : ℕ → LpS n p := fun k => uAct hp1 hptop (seq k).bInv fLp
  have hg_cauchy : CauchySeq gSeq := by
    refine cauchySeq_of_le_geometric (3 / 4) (1 / 4) (by norm_num) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev]
    exact (hstep k (seq k)).1
  have hh_cauchy : CauchySeq hSeq := by
    refine cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k => ?_
    rw [dist_eq_norm, norm_sub_rev, one_mul]
    exact (hstep k (seq k)).2
  obtain ⟨gLp, hg_lim⟩ := cauchySeq_tendsto_of_complete hg_cauchy
  obtain ⟨hLp, hh_lim⟩ := cauchySeq_tendsto_of_complete hh_cauchy
  -- For every k, uAct (seq k).b (hSeq k) = fLp
  have hconst : ∀ k : ℕ, (3 / 4 : ℝ) ^ k • hSeq k + convLp hp1 hptop (gSeq k) (hSeq k) = fLp := by
    intro k
    have h1 : uAct hp1 hptop (seq k).b (hSeq k) = fLp := by
      dsimp only [hSeq]
      rw [← uAct_mul, (seq k).hmul_r, uAct_one]
    simpa only [uAct, (seq k).hb1, gSeq] using h1
  -- Take limit as k -> infty
  have hlim1 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k • hSeq k) atTop (nhds 0) := by
    have ht34 : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_smul] using ht34.smul hh_lim
  have hlim2 : Tendsto (fun k : ℕ => convLp hp1 hptop (gSeq k) (hSeq k)) atTop (nhds (convLp hp1 hptop gLp hLp)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hg_m := Metric.tendsto_atTop.mp hg_lim
    have hh_m := Metric.tendsto_atTop.mp hh_lim
    obtain ⟨K1, hK1⟩ := hh_m 1 zero_lt_one
    obtain ⟨K2, hK2⟩ := hg_m (ε / (2 * (‖hLp‖ + 1))) (by positivity)
    obtain ⟨K3, hK3⟩ := hh_m (ε / (2 * (‖gLp‖ + 1))) (by positivity)
    refine ⟨max K1 (max K2 K3), fun k hk => ?_⟩
    have hk1 : K1 ≤ k := le_trans (le_max_left _ _) hk
    have hk2 : K2 ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hk3 : K3 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
    have hh_bd : ‖hSeq k‖ ≤ ‖hLp‖ + 1 := by
      have h1 : ‖hSeq k - hLp‖ < 1 := by simpa [dist_eq_norm] using hK1 k hk1
      have h2 := norm_sub_norm_le (hSeq k) hLp
      linarith
    have hg_lt : ‖gSeq k - gLp‖ < ε / (2 * (‖hLp‖ + 1)) := by simpa [dist_eq_norm] using hK2 k hk2
    have hh_lt : ‖hSeq k - hLp‖ < ε / (2 * (‖gLp‖ + 1)) := by simpa [dist_eq_norm] using hK3 k hk3
    rw [dist_eq_norm]
    have hsplit : convLp hp1 hptop (gSeq k) (hSeq k) - convLp hp1 hptop gLp hLp =
        convLp hp1 hptop (gSeq k - gLp) (hSeq k) + convLp hp1 hptop gLp (hSeq k - hLp) := by
      rw [convLp_sub_left, convLp_sub_right]; abel
    rw [hsplit]
    have ht1 : ‖convLp hp1 hptop (gSeq k - gLp) (hSeq k)‖ < ε / 2 := by
      have h1 := norm_convLp_le hp1 hptop (gSeq k - gLp) (hSeq k)
      have h2 : ‖gSeq k - gLp‖ * (2 * (‖hLp‖ + 1)) < ε := (lt_div_iff₀ (by positivity)).mp hg_lt
      nlinarith [norm_nonneg (gSeq k - gLp), norm_nonneg (hSeq k)]
    have ht2 : ‖convLp hp1 hptop gLp (hSeq k - hLp)‖ < ε / 2 := by
      have h1 := norm_convLp_le hp1 hptop gLp (hSeq k - hLp)
      have h2 : ‖hSeq k - hLp‖ * (2 * (‖gLp‖ + 1)) < ε := (lt_div_iff₀ (by positivity)).mp hh_lt
      nlinarith [norm_nonneg (hSeq k - hLp), norm_nonneg gLp]
    calc ‖convLp hp1 hptop (gSeq k - gLp) (hSeq k) + convLp hp1 hptop gLp (hSeq k - hLp)‖
        ≤ ‖convLp hp1 hptop (gSeq k - gLp) (hSeq k)‖ + ‖convLp hp1 hptop gLp (hSeq k - hLp)‖ := norm_add_le _ _
      _ < ε := by linarith
  have hlim_sum : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k • hSeq k + convLp hp1 hptop (gSeq k) (hSeq k))
      atTop (nhds (convLp hp1 hptop gLp hLp)) := by
    simpa only [zero_add] using hlim1.add hlim2
  have hlim_const : Tendsto (fun k : ℕ => (3 / 4 : ℝ) ^ k • hSeq k + convLp hp1 hptop (gSeq k) (hSeq k))
      atTop (nhds fLp) := by
    simp_rw [hconst]
    exact tendsto_const_nhds
  exact ⟨gLp, hLp, tendsto_nhds_unique hlim_const hlim_sum⟩

end Mo474653Proof

theorem OMA.solution : type_of% @OMA.S_mo_474653.main := by
  intro n p hp1 hptop f hf
  have : Fact (1 ≤ p) := ⟨hp1⟩
  obtain ⟨gLp, hLp, heq⟩ := Mo474653Proof.cohen_hewitt_Lp hp1 hptop (hf.toLp f)
  refine ⟨(gLp : Mo474653Proof.V n → ℝ), (hLp : Mo474653Proof.V n → ℝ),
    Lp.memLp gLp, Lp.memLp hLp, ?_⟩
  have h1 : f =ᵐ[volume] (hf.toLp f : Mo474653Proof.V n → ℝ) := (MemLp.coeFn_toLp hf).symm
  have h2 : (hf.toLp f : Mo474653Proof.V n → ℝ) =ᵐ[volume]
      (Mo474653Proof.convLp hp1 hptop gLp hLp : Mo474653Proof.V n → ℝ) := by
    rw [heq]
  have h3 := Mo474653Proof.convLp_coeFn hp1 hptop gLp hLp
  exact h1.trans (h2.trans h3)
