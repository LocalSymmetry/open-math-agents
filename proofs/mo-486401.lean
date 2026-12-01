import OMAStatements.S_mo_486401
import Mathlib

open MeasureTheory Set Complex
open scoped FourierTransform

noncomputable section

namespace OMA.P_mo_486401
def wRefl (ψ : ℝ → ℂ) : ℝ → ℂ := fun ξ => star (ψ (-ξ))
def wAutoc (ψ : ℝ → ℂ) : ℝ → ℂ :=
  MeasureTheory.convolution ψ (wRefl ψ) (ContinuousLinearMap.mul ℂ ℂ) volume
def wSq (ψ : ℝ → ℂ) : ℝ → ℝ := fun t => ‖𝓕⁻ ψ t‖ ^ 2

lemma support_wRefl_subset (ψ : ℝ → ℂ) (a : ℝ) (h : Function.support ψ ⊆ Icc (-a) a) :
    Function.support (wRefl ψ) ⊆ Icc (-a) a := by
  intro x hx
  have : -x ∈ Icc (-a) a := h (by simpa [wRefl, Function.mem_support] using hx)
  constructor <;> linarith [this.1, this.2]

lemma support_autoc_gen (ψ : ℝ → ℂ) (a : ℝ) (h : Function.support ψ ⊆ Icc (-a) a) :
    Function.support (wAutoc ψ) ⊆ Icc (-(2 * a)) (2 * a) := by
  refine (support_convolution_subset _).trans ?_
  refine (Set.add_subset_add h (support_wRefl_subset ψ a h)).trans ?_
  refine (Icc_add_Icc_subset _ _ _ _).trans ?_
  intro x hx; constructor <;> linarith [hx.1, hx.2]

lemma support_autoc_eighth (ψ : ℝ → ℂ) (h : Function.support ψ ⊆ Icc (-1/8 : ℝ) (1/8)) :
    Function.support (wAutoc ψ) ⊆ Icc (-1/4 : ℝ) (1/4) := by
  have h' : Function.support ψ ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
    intro x hx; have := h hx; constructor <;> linarith [this.1, this.2]
  intro x hx
  have := support_autoc_gen ψ (1/8) h' hx
  constructor <;> linarith [this.1, this.2]

lemma fourierInv_refl (ψ : ℝ → ℂ) (t : ℝ) : 𝓕⁻ (wRefl ψ) t = star (𝓕⁻ ψ t) := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  simp only [wRefl]
  rw [← integral_neg_eq_self]
  show _ = (starRingEnd ℂ) _
  rw [← integral_conj]
  congr 1
  funext v
  simp only [neg_neg, inner_neg_left, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]
  left
  exact (map_ofNat (starRingEnd ℂ) 2).symm

lemma wRefl_integrable (ψ : ℝ → ℂ) (hψ : Integrable ψ) : Integrable (wRefl ψ) := by
  have h1 : Integrable (fun ξ => ψ (-ξ)) := hψ.comp_neg
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp h1

/-- Hole 2. -/
lemma fourierInv_autoc (ψ : ℝ → ℂ) (hψ : Integrable ψ) (t : ℝ) :
    𝓕⁻ (wAutoc ψ) t = 𝓕⁻ ψ t * 𝓕⁻ (wRefl ψ) t := by
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg,
    Real.fourierInv_eq_fourier_neg]
  exact Real.fourier_mul_convolution_eq hψ (wRefl_integrable ψ hψ) (-t)

lemma wSq_coe (ψ : ℝ → ℂ) (hψ : Integrable ψ) :
    (fun t => ((wSq ψ t : ℝ) : ℂ)) = 𝓕⁻ (wAutoc ψ) := by
  funext t
  rw [fourierInv_autoc ψ hψ t, fourierInv_refl]
  simp only [wSq]
  push_cast
  rw [← Complex.mul_conj']
  rfl

lemma wSq_eq (ψ : SchwartzMap ℝ ℂ) : wSq ψ = fun t => ‖(𝓕⁻ ψ) t‖ ^ 2 := by
  funext t
  simp only [wSq, SchwartzMap.fourierInv_coe]

lemma wSq_continuous (ψ : SchwartzMap ℝ ℂ) : Continuous (wSq ψ) := by
  rw [wSq_eq]
  exact ((𝓕⁻ ψ).continuous.norm).pow 2

lemma wSq_integrable (ψ : SchwartzMap ℝ ℂ) : Integrable (wSq ψ) := by
  rw [wSq_eq]
  set g := 𝓕⁻ ψ
  have hg : Integrable (fun t => ‖g t‖) := g.integrable.norm
  have hb : ∀ᵐ t ∂(volume : Measure ℝ), ‖‖g t‖‖ ≤ ‖g.toBoundedContinuousFunction‖ := by
    refine Filter.Eventually.of_forall (fun t => ?_)
    rw [norm_norm]
    exact g.toBoundedContinuousFunction.norm_coe_le_norm t
  have := hg.bdd_mul (g.continuous.norm.aestronglyMeasurable) hb
  refine this.congr (Filter.Eventually.of_forall (fun t => ?_))
  simp only
  ring

lemma hasCompactSupport_of_Icc (ψ : ℝ → ℂ) (a b : ℝ) (h : Function.support ψ ⊆ Icc a b) :
    HasCompactSupport ψ :=
  isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal h isClosed_Icc)


/-- L5 (a): the modulation frequency is small. -/
theorem L5_eta_le (α : ℝ) (hα0 : 0 < α) (M : ℕ) (hM : 2 / α ≤ M) :
    |1 / (2 * (M : ℝ) * α)| ≤ 1 / 4 := by
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have h2 : 2 ≤ (M : ℝ) * α := by rwa [div_le_iff₀ hα0] at hM
  rw [abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- L5 (b): the phase at a lattice point. -/
theorem L5_phase (α : ℝ) (hα0 : 0 < α) (M : ℕ) (hM : 2 / α ≤ M) (n : ℤ) :
    1 / (2 * (M : ℝ) * α) * (α * n - α / 2) = (2 * n - 1) / (4 * M) := by
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  field_simp
  ring

/-- L5 (c): that phase is never an integer. -/
theorem L5_not_int (M : ℕ) (hM : (0 : ℝ) < M) (n k : ℤ) :
    ((2 * n - 1) / (4 * M) : ℝ) ≠ k := by
  intro h
  have h' : ((2 * n - 1 : ℤ) : ℝ) = ((4 * (M : ℤ) * k : ℤ) : ℝ) := by
    push_cast
    field_simp at h
    linarith
  have h'' : (2 * n - 1 : ℤ) = 4 * ((M : ℤ) * k) := by
    have := Int.cast_injective (α := ℝ) h'
    linarith
  omega

/-- A generic form: if `η (t - x0)` is not an integer, the exponential is not 1. -/
theorem exp_ne_one_of_not_int (η t x0 : ℝ) (h : ∀ k : ℤ, η * (t - x0) ≠ k) :
    Complex.exp (2 * Real.pi * I * η * (t - x0)) ≠ 1 := by
  intro he
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp he
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, I_ne_zero]
  have hc : ((η * (t - x0) : ℝ) : ℂ) = (k : ℂ) := by
    apply mul_left_cancel₀ hne
    push_cast
    linear_combination hk
  exact h k (by exact_mod_cast hc)

/-- L5 (main package): for `α ∈ (0,1)`, `M ≥ 2/α`, `η = 1/(2Mα)`, `x0 = α/2` and every integer `n`. -/
theorem L5_arith (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (M : ℕ) (hM : 2 / α ≤ M) (n : ℤ) :
    |1 / (2 * (M : ℝ) * α)| ≤ 1 / 4 ∧
    1 / (2 * (M : ℝ) * α) * (α * n - α / 2) = (2 * n - 1) / (4 * M) ∧
    (∀ k : ℤ, 1 / (2 * (M : ℝ) * α) * (α * n - α / 2) ≠ k) ∧
    Complex.exp (2 * Real.pi * I * (1 / (2 * (M : ℝ) * α) : ℝ) * ((α * n : ℝ) - (α / 2 : ℝ))) ≠ 1 ∧
    0 < ‖Complex.exp (2 * Real.pi * I * (1 / (2 * (M : ℝ) * α) : ℝ) *
      ((α * n : ℝ) - (α / 2 : ℝ))) - 1‖ ^ 2 := by
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM
  have hph := L5_phase α hα0 M hM n
  have hni : ∀ k : ℤ, 1 / (2 * (M : ℝ) * α) * (α * n - α / 2) ≠ k := by
    intro k; rw [hph]; exact L5_not_int M hMpos n k
  have hne := exp_ne_one_of_not_int (1 / (2 * (M : ℝ) * α)) (α * n) (α / 2) hni
  refine ⟨L5_eta_le α hα0 M hM, hph, hni, hne, ?_⟩
  exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2

/-- L5 (zero at x0): replacing the sample point by `x0` gives 0. -/
theorem L5_zero (η x0 : ℝ) :
    ‖Complex.exp (2 * Real.pi * I * η * ((x0 : ℂ) - x0)) - 1‖ ^ 2 = 0 := by
  simp


/-- Admissible test functions, exactly as in the statement's hypotheses. -/
def Adm (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Integrable f ∧
    Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2)

/-- The positivity half of the disproof: two admissible functions with these sign data
at one point `x0` and on the lattice `α ℤ` contradict any non-negative kernel `h`. -/
theorem no_kernel_of_witness (α : ℝ) (h : ℝ → ℝ) (hh : ∀ t, 0 ≤ h t)
    (x0 : ℝ) (f1 f2 : ℝ → ℝ)
    (H1 : f1 x0 = ∑' n : ℤ, h (x0 - α * (n : ℝ)) * f1 (α * (n : ℝ)))
    (H2 : f2 x0 = ∑' n : ℤ, h (x0 - α * (n : ℝ)) * f2 (α * (n : ℝ)))
    (hx1 : 0 < f1 x0) (hx2 : f2 x0 = 0)
    (h1 : ∀ n : ℤ, 0 ≤ f1 (α * n))
    (h2 : ∀ n : ℤ, 0 ≤ f2 (α * n))
    (h21 : ∀ n : ℤ, f2 (α * n) ≤ 4 * f1 (α * n))
    (hpos : ∀ n : ℤ, 0 < f1 (α * n) → 0 < f2 (α * n)) : False := by
  set a : ℤ → ℝ := fun n => h (x0 - α * (n : ℝ)) * f1 (α * (n : ℝ)) with ha
  set b : ℤ → ℝ := fun n => h (x0 - α * (n : ℝ)) * f2 (α * (n : ℝ)) with hb
  have a_nn : ∀ n, 0 ≤ a n := fun n => mul_nonneg (hh _) (h1 n)
  have b_nn : ∀ n, 0 ≤ b n := fun n => mul_nonneg (hh _) (h2 n)
  have b_le : ∀ n, b n ≤ 4 * a n := fun n => by
    simp only [ha, hb]
    nlinarith [hh (x0 - α * (n : ℝ)), h21 n]
  have sa : Summable a := by
    by_contra hns
    have := tsum_eq_zero_of_not_summable hns
    rw [← H1] at this
    linarith
  have sb : Summable b :=
    Summable.of_nonneg_of_le b_nn b_le (sa.mul_left 4)
  have tb : ∑' n, b n = 0 := by rw [← H2]; exact hx2
  have hb0 : ∀ n, b n = 0 := by
    intro n
    have := (sb.hasSum_iff.mpr tb)
    exact (hasSum_zero_iff_of_nonneg b_nn).mp this ▸ rfl
  -- some term of `a` is positive
  obtain ⟨n, hn⟩ : ∃ n, 0 < a n := by
    by_contra hcon
    push Not at hcon
    have : ∀ n, a n = 0 := fun n => le_antisymm (hcon n) (a_nn n)
    have : ∑' n, a n = 0 := by simp [this]
    rw [← H1] at this
    linarith
  have hhn : 0 < h (x0 - α * (n : ℝ)) := by
    rcases (hh (x0 - α * (n : ℝ))).lt_or_eq with h' | h'
    · exact h'
    · simp only [ha] at hn; rw [← h'] at hn; simp at hn
  have hf1 : 0 < f1 (α * n) := by
    rcases (h1 n).lt_or_eq with h' | h'
    · exact h'
    · simp only [ha] at hn; rw [← h'] at hn; simp at hn
  have := hb0 n
  simp only [hb] at this
  have := mul_pos hhn (hpos n hf1)
  linarith

/-- The reduction: the statement is refuted once, for every `α ∈ (0,1)`, such a witness pair exists. -/
theorem not_main_of_witnesses
    (W : ∀ α ∈ Ioo (0 : ℝ) 1, ∃ x0 : ℝ, ∃ f1 f2 : ℝ → ℝ, Adm f1 ∧ Adm f2 ∧
      0 < f1 x0 ∧ f2 x0 = 0 ∧ (∀ n : ℤ, 0 ≤ f1 (α * n)) ∧ (∀ n : ℤ, 0 ≤ f2 (α * n)) ∧
      (∀ n : ℤ, f2 (α * n) ≤ 4 * f1 (α * n)) ∧ (∀ n : ℤ, 0 < f1 (α * n) → 0 < f2 (α * n))) :
    ¬ (∃ α ∈ Ioo (0 : ℝ) 1, ∃ h : ℝ → ℝ, (∀ t : ℝ, 0 ≤ h t) ∧
      ∀ f : ℝ → ℝ, Continuous f → Integrable f →
        Function.support (𝓕 (fun t : ℝ => (f t : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) →
          ∀ x : ℝ, f x = ∑' n : ℤ, h (x - α * (n : ℝ)) * f (α * (n : ℝ))) := by
  rintro ⟨α, hα, h, hh, H⟩
  obtain ⟨x0, f1, f2, A1, A2, hx1, hx2, h1, h2, h21, hpos⟩ := W α hα
  exact no_kernel_of_witness α h hh x0 f1 f2 (H f1 A1.1 A1.2.1 A1.2.2 x0)
    (H f2 A2.1 A2.2.1 A2.2.2 x0) hx1 hx2 h1 h2 h21 hpos



def bumpB : ContDiffBump (0 : ℝ) := ⟨1/16, 1/8, by norm_num, by norm_num⟩
def psiFun : ℝ → ℂ := fun x => ((bumpB x : ℝ) : ℂ)
lemma psiFun_contDiff : ContDiff ℝ (↑(⊤ : ℕ∞)) psiFun :=
  Complex.ofRealCLM.contDiff.comp bumpB.contDiff
lemma psiFun_hcs : HasCompactSupport psiFun :=
  bumpB.hasCompactSupport.comp_left Complex.ofReal_zero
def psiB : SchwartzMap ℝ ℂ := psiFun_hcs.toSchwartzMap psiFun_contDiff
lemma psiB_coe : (psiB : ℝ → ℂ) = psiFun := rfl

lemma bumpB_support : Function.support (bumpB : ℝ → ℝ) ⊆ Icc (-1/8 : ℝ) (1/8) := by
  rw [bumpB.support_eq]
  intro v hv
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
  have : bumpB.rOut = 1/8 := rfl
  rw [this, abs_lt] at hv
  constructor <;> linarith [hv.1, hv.2]

lemma psiB_support : Function.support (psiB : ℝ → ℂ) ⊆ Icc (-1/8 : ℝ) (1/8) := by
  intro v hv
  apply bumpB_support
  simpa [psiB_coe, psiFun, Function.mem_support] using hv

lemma psiB_real_nonneg (x : ℝ) : psiB x = (((psiB x).re : ℝ) : ℂ) ∧ 0 ≤ (psiB x).re := by
  rw [psiB_coe]; simp only [psiFun, Complex.ofReal_re]
  exact ⟨trivial, bumpB.nonneg⟩

lemma psiB_zero : psiB 0 = 1 := by
  rw [psiB_coe]; simp only [psiFun]
  rw [bumpB.one_of_mem_closedBall (by simp; norm_num [bumpB])]
  simp

lemma psiB_ne_zero : psiB ≠ 0 := by
  intro h
  have := psiB_zero
  rw [h] at this
  simp at this

lemma fourierInv_psiB_re_pos (x : ℝ) (hx : |x| ≤ 1/2) : 0 < (𝓕⁻ (psiB : ℝ → ℂ) x).re := by
  rw [psiB_coe, Real.fourierInv_eq]
  have hint : Integrable (fun v : ℝ => 𝐞 (inner ℝ v x) • psiFun v) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const)).smul
        psiFun_contDiff.continuous
    · exact psiFun_hcs.smul_left
  have hre : (∫ v : ℝ, 𝐞 (inner ℝ v x) • psiFun v).re
      = ∫ v : ℝ, Real.cos (2 * Real.pi * (x * v)) * bumpB v := by
    rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    congr 1; funext v
    simp [psiFun, Circle.smul_def, Real.fourierChar_apply, Complex.exp_re]
  rw [hre]
  have hcont : Continuous (fun v : ℝ => Real.cos (2 * Real.pi * (x * v)) * bumpB v) :=
    (Real.continuous_cos.comp (continuous_const.mul (continuous_const.mul continuous_id))).mul
      bumpB.continuous
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    bumpB.hasCompactSupport.mul_left ?_ ?_
  · intro v
    simp only [Pi.zero_apply]
    by_cases hb : bumpB v = 0
    · rw [hb, mul_zero]
    · have hv : v ∈ Icc (-1/8 : ℝ) (1/8) := bumpB_support hb
      have hv' : |v| ≤ 1/8 := abs_le.mpr ⟨by linarith [hv.1], hv.2⟩
      have hxv : |x * v| ≤ 1/16 := by
        rw [abs_mul]
        calc |x| * |v| ≤ 1/2 * (1/8) := mul_le_mul hx hv' (abs_nonneg _) (by norm_num)
          _ = 1/16 := by norm_num
      have hb' := abs_le.mp hxv
      apply mul_nonneg _ bumpB.nonneg
      apply Real.cos_nonneg_of_mem_Icc
      constructor <;> nlinarith [Real.pi_pos, hb'.1, hb'.2]
  · rw [bumpB.one_of_mem_closedBall (by simp; norm_num [bumpB])]
    simp

lemma fourierInv_psiB_ne_zero (x : ℝ) (hx : |x| ≤ 1/2) : 𝓕⁻ (psiB : ℝ → ℂ) x ≠ 0 := by
  intro h
  have := fourierInv_psiB_re_pos x hx
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this


lemma L4_bump : ∃ ψ : SchwartzMap ℝ ℂ, Function.support (ψ : ℝ → ℂ) ⊆ Icc (-1/8 : ℝ) (1/8) ∧
    ∀ x : ℝ, |x| ≤ 1 / 2 → 𝓕⁻ (ψ : ℝ → ℂ) x ≠ 0 :=
  ⟨psiB, psiB_support, fun x hx => fourierInv_psiB_ne_zero x hx⟩


lemma fourierInv_shift (ψ : ℝ → ℂ) (η t : ℝ) :
    𝓕⁻ (fun ξ => ψ (ξ - η)) t = Complex.exp (2 * Real.pi * I * η * t) * 𝓕⁻ ψ t := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq]
  rw [← integral_add_right_eq_self (fun v => 𝐞 (inner ℝ v t) • ψ (v - η)) η]
  simp only [add_sub_cancel_right]
  rw [← integral_const_mul]
  congr 1; funext v
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    RCLike.inner_apply, conj_trivial]
  rw [← mul_assoc (cexp _), ← Complex.exp_add]
  congr 2
  push_cast
  ring

lemma integrand_integrable (f : ℝ → ℂ) (hf : Integrable f) (t : ℝ) :
    Integrable (fun v : ℝ => 𝐞 (inner ℝ v t) • f v) := by
  have := (Real.fourierIntegral_convergent_iff (μ := volume) (-t)).mpr hf
  simpa [inner_neg_right] using this

lemma fourierInv_lin (ψ : ℝ → ℂ) (hi : Integrable ψ) (c : ℂ) (η t : ℝ) :
    𝓕⁻ (fun ξ => c * ψ (ξ - η) - ψ ξ) t = c * 𝓕⁻ (fun ξ => ψ (ξ - η)) t - 𝓕⁻ ψ t := by
  have h1 : Integrable (fun ξ => ψ (ξ - η)) := hi.comp_sub_right η
  rw [Real.fourierInv_eq, Real.fourierInv_eq, Real.fourierInv_eq]
  rw [← integral_const_mul, ← integral_sub ((integrand_integrable _ h1 t).const_mul c)
    (integrand_integrable _ hi t)]
  congr 1; funext v
  simp only [smul_eq_mul, Circle.smul_def]
  ring

/-- Band doubling for a general continuous integrable compactly supported `ψ`. -/
lemma autoc_band (ψ : ℝ → ℂ) (a : ℝ) (hc : Continuous ψ) (hi : Integrable ψ)
    (h : Function.support ψ ⊆ Icc (-a) a) (hint : Integrable (wSq ψ)) :
    Function.support (𝓕 (fun t : ℝ => ((wSq ψ t : ℝ) : ℂ))) ⊆ Icc (-(2 * a)) (2 * a) := by
  have hRi : Integrable (wRefl ψ) := wRefl_integrable ψ hi
  have hcont : Continuous (wAutoc ψ) :=
    (hasCompactSupport_of_Icc ψ _ _ h).continuous_convolution_left _ hc hRi.locallyIntegrable
  have hint2 : Integrable (wAutoc ψ) := hi.integrable_convolution _ hRi
  have hF : 𝓕 (wAutoc ψ) = fun x => ((wSq ψ (-x) : ℝ) : ℂ) := by
    funext x
    have e1 := Real.fourierInv_eq_fourier_neg (wAutoc ψ) (-x)
    rw [neg_neg] at e1
    rw [← e1, ← wSq_coe ψ hi]
  have hFi : Integrable (𝓕 (wAutoc ψ)) := by
    rw [hF]
    exact hint.comp_neg.ofReal
  rw [wSq_coe ψ hi, hcont.fourier_fourierInv_eq hint2 hFi]
  exact support_autoc_gen ψ a h

/-- The modulation factor. -/
def wE (η x0 t : ℝ) : ℂ := Complex.exp (2 * Real.pi * I * (η : ℂ) * ((t : ℂ) - (x0 : ℂ)))

/-- The second frequency-side function. -/
def psi2 (ψ : ℝ → ℂ) (η x0 : ℝ) : ℝ → ℂ := fun ξ =>
  Complex.exp (-(2 * Real.pi * I * (η : ℂ) * (x0 : ℂ))) * ψ (ξ - η) - ψ ξ

lemma fourierInv_psi2 (ψ : ℝ → ℂ) (hi : Integrable ψ) (η x0 t : ℝ) :
    𝓕⁻ (psi2 ψ η x0) t = (wE η x0 t - 1) * 𝓕⁻ ψ t := by
  unfold psi2
  rw [fourierInv_lin ψ hi, fourierInv_shift]
  unfold wE
  rw [sub_mul, one_mul, ← mul_assoc, ← Complex.exp_add]
  congr 3
  ring

lemma wSq_psi2 (ψ : ℝ → ℂ) (hi : Integrable ψ) (η x0 t : ℝ) :
    wSq (psi2 ψ η x0) t = ‖wE η x0 t - 1‖ ^ 2 * wSq ψ t := by
  simp only [wSq, fourierInv_psi2 ψ hi, norm_mul, mul_pow]

lemma wE_sub_le (η x0 t : ℝ) : ‖wE η x0 t - 1‖ ^ 2 ≤ 4 := by
  have h1 : ‖wE η x0 t‖ = 1 := by
    unfold wE
    simp [Complex.norm_exp]
  have h2 : ‖wE η x0 t - 1‖ ≤ 2 := by
    calc ‖wE η x0 t - 1‖ ≤ ‖wE η x0 t‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [h1, norm_one]; norm_num
  have h3 := norm_nonneg (wE η x0 t - 1)
  nlinarith

lemma wE_cont (η x0 : ℝ) : Continuous (fun t => ‖wE η x0 t - 1‖ ^ 2) := by
  unfold wE
  fun_prop

lemma wE_self (η x0 : ℝ) : wE η x0 x0 = 1 := by
  simp [wE]

lemma psi2_support (ψ : ℝ → ℂ) (η x0 : ℝ) (hη : |η| ≤ 1 / 8)
    (h : Function.support ψ ⊆ Icc (-1/8 : ℝ) (1/8)) :
    Function.support (psi2 ψ η x0) ⊆ Icc (-(1/4 : ℝ)) (1/4) := by
  intro ξ hξ
  have hab := abs_le.mp hη
  by_cases h0 : ψ ξ = 0
  · have hne : ψ (ξ - η) ≠ 0 := by
      intro h'
      apply hξ
      simp [psi2, h0, h']
    have := h hne
    constructor <;> linarith [this.1, this.2, hab.1, hab.2]
  · have := h h0
    constructor <;> linarith [this.1, this.2]

/-- The witness pair for one `α`, given the bump. -/
lemma witness (ψ : SchwartzMap ℝ ℂ) (hs : Function.support (ψ : ℝ → ℂ) ⊆ Icc (-1/8 : ℝ) (1/8))
    (hnz : ∀ x : ℝ, |x| ≤ 1 / 2 → 𝓕⁻ (ψ : ℝ → ℂ) x ≠ 0) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) :
    ∃ x0 : ℝ, ∃ f1 f2 : ℝ → ℝ, Adm f1 ∧ Adm f2 ∧
      0 < f1 x0 ∧ f2 x0 = 0 ∧ (∀ n : ℤ, 0 ≤ f1 (α * n)) ∧ (∀ n : ℤ, 0 ≤ f2 (α * n)) ∧
      (∀ n : ℤ, f2 (α * n) ≤ 4 * f1 (α * n)) ∧ (∀ n : ℤ, 0 < f1 (α * n) → 0 < f2 (α * n)) := by
  obtain ⟨hα0, hα1⟩ := hα
  set M : ℕ := ⌈4 / α⌉₊ with hMdef
  have hM4 : 4 / α ≤ M := Nat.le_ceil _
  have hM2 : 2 / α ≤ M := le_trans (div_le_div_of_nonneg_right (by norm_num) hα0.le) hM4
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le (by positivity) hM4
  set η : ℝ := 1 / (2 * (M : ℝ) * α) with hηdef
  have hMa : 4 ≤ (M : ℝ) * α := by rwa [div_le_iff₀ hα0] at hM4
  have hη : |η| ≤ 1 / 8 := by
    rw [hηdef, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set x0 : ℝ := α / 2 with hx0
  have hψi : Integrable (ψ : ℝ → ℂ) := ψ.integrable
  have hs' : Function.support (ψ : ℝ → ℂ) ⊆ Icc (-(1/8 : ℝ)) (1/8) := by
    intro x hx; have := hs hx; constructor <;> linarith [this.1, this.2]
  set ψ2 := psi2 (ψ : ℝ → ℂ) η x0 with hψ2
  have hf2eq : ∀ t, wSq ψ2 t = ‖wE η x0 t - 1‖ ^ 2 * wSq ψ t := fun t => wSq_psi2 _ hψi η x0 t
  have hf2fun : wSq ψ2 = fun t => ‖wE η x0 t - 1‖ ^ 2 * wSq ψ t := funext hf2eq
  have hf1c := wSq_continuous ψ
  have hf1i := wSq_integrable ψ
  have hf2c : Continuous (wSq ψ2) := by rw [hf2fun]; exact (wE_cont η x0).mul hf1c
  have hf2i : Integrable (wSq ψ2) := by
    rw [hf2fun]
    refine hf1i.bdd_mul (c := 4) (wE_cont η x0).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun t => ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact wE_sub_le η x0 t
  have hψ2c : Continuous ψ2 := by
    rw [hψ2]; unfold psi2
    have := ψ.continuous
    fun_prop
  have hψ2i : Integrable ψ2 := by
    rw [hψ2]; unfold psi2
    exact ((hψi.comp_sub_right η).const_mul _).sub hψi
  have hband1 : Function.support (𝓕 (fun t : ℝ => ((wSq ψ t : ℝ) : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro x hx
    have := autoc_band ψ (1/8) ψ.continuous hψi hs' hf1i hx
    constructor <;> linarith [this.1, this.2]
  have hband2 : Function.support (𝓕 (fun t : ℝ => ((wSq ψ2 t : ℝ) : ℂ))) ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro x hx
    have := autoc_band ψ2 (1/4) hψ2c hψ2i (psi2_support _ η x0 hη hs) hf2i hx
    constructor <;> linarith [this.1, this.2]
  refine ⟨x0, wSq ψ, wSq ψ2, ⟨hf1c, hf1i, hband1⟩, ⟨hf2c, hf2i, hband2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : |x0| ≤ 1 / 2 := by
      rw [hx0, abs_of_pos (by positivity)]; linarith
    have := hnz x0 hx
    simp only [wSq]
    positivity
  · rw [hf2eq, wE_self]; simp
  · intro n; simp only [wSq]; positivity
  · intro n; simp only [wSq]; positivity
  · intro n
    rw [hf2eq]
    have := wE_sub_le η x0 (α * n)
    have h0 : 0 ≤ wSq ψ (α * n) := by simp only [wSq]; positivity
    nlinarith
  · intro n hn
    rw [hf2eq]
    have hL := (L5_arith α hα0 hα1 M hM2 n).2.2.2.2
    have hE : wE η x0 (α * n) = Complex.exp (2 * Real.pi * I * (1 / (2 * (M : ℝ) * α) : ℝ) *
        ((α * n : ℝ) - (α / 2 : ℝ))) := by
      simp only [wE, hηdef, hx0]
    rw [hE]
    exact mul_pos hL hn


end OMA.P_mo_486401

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486401.main) := by
  obtain ⟨ψ, hs, hnz⟩ := OMA.P_mo_486401.L4_bump
  exact OMA.P_mo_486401.not_main_of_witnesses
    (fun α hα => OMA.P_mo_486401.witness ψ hs hnz α hα)
