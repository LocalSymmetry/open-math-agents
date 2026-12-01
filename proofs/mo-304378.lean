import OMAStatements.S_mo_304378
import Mathlib

-- Disproof of pending statement mo-304378 (pull request 119788), verified faithful against
-- MathOverflow 304378: there is no cancellation as X -> infty because integrating
-- Im(primeExponentialSum X) / X^2 over (2, N] exchanges with the finite sum over primes p <= N
-- to give sum_{p <= N} (1/p) * int_1^{N/p} sin(2*pi*v)/v^2 dv.
-- Every tail integral int_1^R sin(2*pi*v)/v^2 dv is >= 0 for R >= 1 and >= c_0 > 0 for R >= 2,
-- whereas |primeExponentialSum X| <= (c_0/2) * pi(X) for large X bounds the integral by
-- B + (c_0/2) * sum_{p <= N} 1/p, forcing sum_{p <= N} 1/p to be bounded and contradicting
-- Euler's theorem Nat.Primes.not_summable_one_div.

open Set MeasureTheory Filter Topology Real Complex OMA.S_mo_304378

namespace Mo304378Disproof

open Classical

noncomputable section

def sinWeight (v : ℝ) : ℝ := Real.sin (2 * π * v) / v ^ 2

lemma continuousOn_sinWeight {a b : ℝ} (ha : 0 < a) : ContinuousOn sinWeight (Icc a b) := by
  unfold sinWeight
  refine (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
    (continuous_pow 2).continuousOn fun v hv => ?_
  have hvpos : 0 < v := lt_of_lt_of_le ha hv.1
  exact pow_ne_zero 2 hvpos.ne'

lemma intervalIntegrable_sinWeight {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable sinWeight volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  exact continuousOn_sinWeight ha

lemma sin_two_pi_add_nat (k : ℕ) (u : ℝ) :
    Real.sin (2 * π * ((k : ℝ) + u)) = Real.sin (2 * π * u) := by
  have heq : 2 * π * ((k : ℝ) + u) = 2 * π * u + (k : ℕ) * (2 * π) := by ring
  rw [heq, Real.sin_add_nat_mul_two_pi]

lemma sin_two_pi_ge_zero_on_first_half {k : ℕ} {v : ℝ}
    (hv1 : (k : ℝ) ≤ v) (hv2 : v ≤ (k : ℝ) + 1 / 2) :
    0 ≤ Real.sin (2 * π * v) := by
  have heq : v = (k : ℝ) + (v - (k : ℝ)) := by ring
  rw [heq, sin_two_pi_add_nat]
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]

lemma sin_two_pi_le_zero_on_second_half {k : ℕ} {v : ℝ}
    (hv1 : (k : ℝ) + 1 / 2 ≤ v) (hv2 : v ≤ (k : ℝ) + 1) :
    Real.sin (2 * π * v) ≤ 0 := by
  have heq : 2 * π * v = 2 * π * (v - (k : ℝ) - 1 / 2) + π + (k : ℕ) * (2 * π) := by ring
  rw [heq, Real.sin_add_nat_mul_two_pi, Real.sin_add_pi]
  have hnonneg : 0 ≤ Real.sin (2 * π * (v - (k : ℝ) - 1 / 2)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  linarith

lemma integral_sinWeight_unit_eq (k : ℕ) (hk : 1 ≤ k) :
    (∫ v in (k : ℝ)..((k : ℝ) + 1), sinWeight v) =
      ∫ v in (k : ℝ)..((k : ℝ) + 1 / 2),
        Real.sin (2 * π * v) * (1 / v ^ 2 - 1 / (v + 1 / 2) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint1 : IntervalIntegrable sinWeight volume (k : ℝ) ((k : ℝ) + 1 / 2) :=
    intervalIntegrable_sinWeight hkpos (by linarith)
  have hint2 : IntervalIntegrable sinWeight volume ((k : ℝ) + 1 / 2) ((k : ℝ) + 1) :=
    intervalIntegrable_sinWeight (by linarith) (by linarith)
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hshift : (∫ v in ((k : ℝ) + 1 / 2)..((k : ℝ) + 1), sinWeight v) =
      ∫ v in (k : ℝ)..((k : ℝ) + 1 / 2), sinWeight (v + 1 / 2) := by
    have h := intervalIntegral.integral_comp_add_right sinWeight (1 / 2 : ℝ)
      (a := (k : ℝ)) (b := (k : ℝ) + 1 / 2)
    have h1 : (k : ℝ) + 1 / 2 + 1 / 2 = (k : ℝ) + 1 := by ring
    rw [h1] at h
    exact h.symm
  rw [hshift]
  have hint2' : IntervalIntegrable (fun v => sinWeight (v + 1 / 2)) volume (k : ℝ) ((k : ℝ) + 1 / 2) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith)]
    refine (Real.continuous_sin.comp (continuous_const.mul (continuous_id.add continuous_const))).continuousOn.div
      ((continuous_id.add continuous_const).pow 2).continuousOn fun v hv => ?_
    have hvpos : 0 < v + 1 / 2 := by linarith [hv.1]
    exact pow_ne_zero 2 hvpos.ne'
  rw [← intervalIntegral.integral_add hint1 hint2']
  refine intervalIntegral.integral_congr fun v _ => ?_
  unfold sinWeight
  have hsin : Real.sin (2 * π * (v + 1 / 2)) = -Real.sin (2 * π * v) := by
    have : 2 * π * (v + 1 / 2) = 2 * π * v + π := by ring
    rw [this, Real.sin_add_pi]
  rw [hsin]
  ring

lemma integral_sinWeight_unit_nonneg (k : ℕ) (hk : 1 ≤ k) :
    0 ≤ ∫ v in (k : ℝ)..((k : ℝ) + 1), sinWeight v := by
  rw [integral_sinWeight_unit_eq k hk]
  refine intervalIntegral.integral_nonneg (by linarith) fun v hv => ?_
  have hsin : 0 ≤ Real.sin (2 * π * v) := sin_two_pi_ge_zero_on_first_half hv.1 hv.2
  have hvpos : 0 < v := lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hv.1
  have hdiff : 0 ≤ 1 / v ^ 2 - 1 / (v + 1 / 2) ^ 2 := by
    have hlt : v ^ 2 ≤ (v + 1 / 2) ^ 2 := by nlinarith
    have hinv : 1 / (v + 1 / 2) ^ 2 ≤ 1 / v ^ 2 :=
      one_div_le_one_div_of_le (pow_pos hvpos 2) hlt
    linarith
  exact mul_nonneg hsin hdiff

def c0 : ℝ := ∫ v in (1 : ℝ)..(2 : ℝ), sinWeight v

lemma c0_pos : 0 < c0 := by
  unfold c0
  rw [show (∫ v in (1 : ℝ)..(2 : ℝ), sinWeight v) =
      ∫ v in ((1 : ℕ) : ℝ)..(((1 : ℕ) : ℝ) + 1), sinWeight v by norm_num,
    integral_sinWeight_unit_eq 1 le_rfl]
  let f : ℝ → ℝ := fun v => Real.sin (2 * π * v) * (1 / v ^ 2 - 1 / (v + 1 / 2) ^ 2)
  change 0 < ∫ v in ((1 : ℕ) : ℝ)..(((1 : ℕ) : ℝ) + 1 / 2), f v
  refine intervalIntegral.integral_pos (by norm_num) ?_ ?_ ?_
  · refine (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.div (continuous_pow 2).continuousOn fun v hv => ?_
      have hv1 : (1 : ℝ) ≤ v := by simpa using hv.1
      exact pow_ne_zero 2 (by linarith)
    · refine continuousOn_const.div ((continuous_id.add continuous_const).pow 2).continuousOn fun v hv => ?_
      have hv1 : (1 : ℝ) ≤ v := by simpa using hv.1
      exact pow_ne_zero 2 (by linarith)
  · intro v hv
    have hsin : 0 ≤ Real.sin (2 * π * v) := sin_two_pi_ge_zero_on_first_half hv.1.le hv.2
    have hv1 : (1 : ℝ) ≤ v := by simpa using hv.1.le
    have hvpos : 0 < v := by linarith
    have hdiff : 0 ≤ 1 / v ^ 2 - 1 / (v + 1 / 2) ^ 2 := by
      have hlt : v ^ 2 ≤ (v + 1 / 2) ^ 2 := by nlinarith
      linarith [one_div_le_one_div_of_le (pow_pos hvpos 2) hlt]
    exact mul_nonneg hsin hdiff
  · refine ⟨(5 / 4 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp only [f]
    have hsin : Real.sin (2 * π * (5 / 4 : ℝ)) = 1 := by
      have : 2 * π * (5 / 4 : ℝ) = π / 2 + 2 * π := by ring
      rw [this, Real.sin_add_two_pi, Real.sin_pi_div_two]
    rw [hsin]
    norm_num

lemma integral_sinWeight_nat_nonneg (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) :
    0 ≤ ∫ v in (a : ℝ)..(b : ℝ), sinWeight v := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have h1 : IntervalIntegrable sinWeight volume (a : ℝ) (m : ℝ) :=
      intervalIntegrable_sinWeight (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr hm)
    have h2 : IntervalIntegrable sinWeight volume (m : ℝ) ((m : ℝ) + 1) :=
      intervalIntegrable_sinWeight (Nat.cast_pos.mpr (by omega)) (by linarith)
    rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    exact add_nonneg ih (integral_sinWeight_unit_nonneg m (le_trans ha hm))

lemma integral_sinWeight_tail_nonneg {k : ℕ} (hk : 1 ≤ k) {R : ℝ}
    (hR1 : (k : ℝ) ≤ R) (hR2 : R ≤ (k : ℝ) + 1) :
    0 ≤ ∫ v in (k : ℝ)..R, sinWeight v := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hhalf : R ≤ (k : ℝ) + 1 / 2
  · refine intervalIntegral.integral_nonneg hR1 fun v hv => ?_
    unfold sinWeight
    exact div_nonneg (sin_two_pi_ge_zero_on_first_half hv.1 (le_trans hv.2 hhalf)) (sq_nonneg v)
  · push_neg at hhalf
    have hint1 : IntervalIntegrable sinWeight volume (k : ℝ) R :=
      intervalIntegrable_sinWeight hkpos hR1
    have hint2 : IntervalIntegrable sinWeight volume R ((k : ℝ) + 1) :=
      intervalIntegrable_sinWeight (lt_of_lt_of_le hkpos hR1) hR2
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hwhole : 0 ≤ ∫ v in (k : ℝ)..((k : ℝ) + 1), sinWeight v :=
      integral_sinWeight_unit_nonneg k hk
    have hrem : (∫ v in R..((k : ℝ) + 1), sinWeight v) ≤ 0 := by
      have hneg : 0 ≤ ∫ v in R..((k : ℝ) + 1), -sinWeight v := by
        refine intervalIntegral.integral_nonneg hR2 fun v hv => ?_
        unfold sinWeight
        have hsin : Real.sin (2 * π * v) ≤ 0 :=
          sin_two_pi_le_zero_on_second_half (le_trans hhalf.le hv.1) hv.2
        have hdiv : Real.sin (2 * π * v) / v ^ 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hsin (sq_nonneg v)
        linarith
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    linarith

lemma integral_sinWeight_nonneg {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ ∫ v in (1 : ℝ)..R, sinWeight v := by
  let m : ℕ := ⌊R⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by exact_mod_cast hR)
  have hmR : (m : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRm : R ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one R).le
  have hint1 : IntervalIntegrable sinWeight volume (1 : ℝ) (m : ℝ) :=
    intervalIntegrable_sinWeight zero_lt_one (by exact_mod_cast hm1)
  have hint2 : IntervalIntegrable sinWeight volume (m : ℝ) R :=
    intervalIntegrable_sinWeight (Nat.cast_pos.mpr (by omega)) hmR
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hpart1 : 0 ≤ ∫ v in (1 : ℝ)..(m : ℝ), sinWeight v := by
    simpa using integral_sinWeight_nat_nonneg 1 m le_rfl hm1
  exact add_nonneg hpart1 (integral_sinWeight_tail_nonneg hm1 hmR hRm)

lemma integral_sinWeight_ge_c0 {R : ℝ} (hR : 2 ≤ R) :
    c0 ≤ ∫ v in (1 : ℝ)..R, sinWeight v := by
  let m : ℕ := ⌊R⌋₊
  have hm2 : 2 ≤ m := Nat.le_floor (by exact_mod_cast hR)
  have hmR : (m : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hRm : R ≤ (m : ℝ) + 1 := (Nat.lt_floor_add_one R).le
  have hint1 : IntervalIntegrable sinWeight volume (1 : ℝ) (2 : ℝ) :=
    intervalIntegrable_sinWeight zero_lt_one (by norm_num)
  have hint2 : IntervalIntegrable sinWeight volume (2 : ℝ) (m : ℝ) :=
    intervalIntegrable_sinWeight (by norm_num) (by exact_mod_cast hm2)
  have hint3 : IntervalIntegrable sinWeight volume (m : ℝ) R :=
    intervalIntegrable_sinWeight (Nat.cast_pos.mpr (by omega)) hmR
  have hsplit1 : (∫ v in (1 : ℝ)..R, sinWeight v) =
      (∫ v in (1 : ℝ)..(2 : ℝ), sinWeight v) + (∫ v in (2 : ℝ)..R, sinWeight v) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1
      (intervalIntegrable_sinWeight (by norm_num) hR)).symm
  have hsplit2 : (∫ v in (2 : ℝ)..R, sinWeight v) =
      (∫ v in (2 : ℝ)..(m : ℝ), sinWeight v) + (∫ v in (m : ℝ)..R, sinWeight v) :=
    (intervalIntegral.integral_add_adjacent_intervals hint2 hint3).symm
  rw [hsplit1, hsplit2]
  have hpart2 : 0 ≤ ∫ v in (2 : ℝ)..(m : ℝ), sinWeight v := by
    simpa using integral_sinWeight_nat_nonneg 2 m (by omega) hm2
  have hpart3 : 0 ≤ ∫ v in (m : ℝ)..R, sinWeight v :=
    integral_sinWeight_tail_nonneg (by omega) hmR hRm
  unfold c0
  linarith

def imSum (X : ℝ) : ℝ := (primeExponentialSum X).im

lemma imSum_eq (X : ℝ) :
    imSum X = ∑ p ∈ Nat.primesLE ⌊X⌋₊, Real.sin (2 * π * X / (p : ℝ)) := by
  unfold imSum primeExponentialSum
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Complex.exp_ofReal_mul_I_im (2 * π * X / (p : ℝ))

lemma primesLE_floor_eq_filter {N : ℕ} {X : ℝ} (hX0 : 0 ≤ X) (hXN : X ≤ (N : ℝ)) :
    Nat.primesLE ⌊X⌋₊ = (Nat.primesLE N).filter (fun p : ℕ => (p : ℝ) ≤ X) := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter]
  constructor
  · rintro ⟨hpX, hp⟩
    have hpR : (p : ℝ) ≤ X := (Nat.le_floor_iff hX0).mp hpX
    have hpN : p ≤ N := by exact_mod_cast le_trans hpR hXN
    exact ⟨⟨hpN, hp⟩, hpR⟩
  · rintro ⟨⟨_, hp⟩, hpR⟩
    exact ⟨(Nat.le_floor_iff hX0).mpr hpR, hp⟩

lemma Ioc_inter_Ici_ae_eq {p N : ℕ} (hp2 : 2 ≤ p) (_hpN : p ≤ N) :
    (Ici (p : ℝ) ∩ Ioc (2 : ℝ) (N : ℝ) : Set ℝ) =ᵐ[volume] Ioc (p : ℝ) (N : ℝ) := by
  have hsub : symmDiff (Ici (p : ℝ) ∩ Ioc (2 : ℝ) (N : ℝ)) (Ioc (p : ℝ) (N : ℝ)) ⊆ {(p : ℝ)} := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc,
      Set.mem_singleton_iff] at hx ⊢
    rcases hx with ⟨⟨hxp, hx2, hxN⟩, hnot⟩ | ⟨⟨hxp, hxN⟩, hnot⟩
    · by_contra hne
      have hgt : (p : ℝ) < x := lt_of_le_of_ne hxp (Ne.symm hne)
      exact hnot ⟨hgt, hxN⟩
    · exfalso
      have hp2R : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact hnot ⟨hxp.le, lt_of_le_of_lt hp2R hxp, hxN⟩
  rw [MeasureTheory.ae_eq_set]
  have h0 : volume (symmDiff (Ici (p : ℝ) ∩ Ioc (2 : ℝ) (N : ℝ)) (Ioc (p : ℝ) (N : ℝ))) = 0 :=
    measure_mono_null hsub (by simp)
  rw [symmDiff_def] at h0
  exact ⟨measure_mono_null subset_union_left h0, measure_mono_null subset_union_right h0⟩

lemma integral_imSum_div_sq (N : ℕ) (_hN : 2 ≤ N) :
    (∫ X in Ioc (2 : ℝ) (N : ℝ), imSum X / X ^ 2) =
      ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), sinWeight v := by
  have hcongr : EqOn (fun X => imSum X / X ^ 2)
      (fun X => ∑ p ∈ Nat.primesLE N,
        (Ici (p : ℝ)).indicator (fun Y => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2) X)
      (Ioc (2 : ℝ) (N : ℝ)) := by
    intro X hX
    dsimp only
    rw [imSum_eq, Finset.sum_div, primesLE_floor_eq_filter (by linarith [hX.1]) hX.2,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (p : ℝ) ≤ X
    · simp [hp]
    · simp [hp]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hint : ∀ p ∈ Nat.primesLE N,
      IntegrableOn ((Ici (p : ℝ)).indicator (fun Y => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2))
        (Ioc (2 : ℝ) (N : ℝ)) volume := by
    intro p _
    have hcont : ContinuousOn (fun Y : ℝ => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2)
        (Icc (2 : ℝ) (N : ℝ)) := by
      refine (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).continuousOn.div
        (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
    have hint0 : IntegrableOn (fun Y : ℝ => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2)
        (Ioc (2 : ℝ) (N : ℝ)) volume :=
      (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
    exact hint0.indicator measurableSet_Ici
  rw [MeasureTheory.integral_finsetSum (Nat.primesLE N) hint]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpN : p ≤ N := (Nat.mem_primesLE.mp hp).1
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    MeasureTheory.setIntegral_congr_set (Ioc_inter_Ici_ae_eq hp2 hpN),
    ← intervalIntegral.integral_of_le (Nat.cast_le.mpr hpN)]
  have hsub := intervalIntegral.integral_comp_mul_left
    (fun X : ℝ => Real.sin (2 * π * X / (p : ℝ)) / X ^ 2)
    (a := (1 : ℝ)) (b := (N : ℝ) / (p : ℝ)) (c := (p : ℝ)) hppos.ne'
  have hc1 : (p : ℝ) * 1 = (p : ℝ) := mul_one _
  have hc2 : (p : ℝ) * ((N : ℝ) / (p : ℝ)) = (N : ℝ) := mul_div_cancel₀ _ hppos.ne'
  rw [hc1, hc2, smul_eq_mul] at hsub
  have heq_in : (∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)),
      Real.sin (2 * π * ((p : ℝ) * v) / (p : ℝ)) / ((p : ℝ) * v) ^ 2) =
      (1 / (p : ℝ) ^ 2) * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), sinWeight v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    unfold sinWeight
    have hmul : 2 * π * ((p : ℝ) * v) / (p : ℝ) = 2 * π * v := by
      field_simp [hppos.ne']
    rw [hmul]
    field_simp [hppos.ne']
  rw [heq_in] at hsub
  calc (∫ x in (p : ℝ)..(N : ℝ), Real.sin (2 * π * x / (p : ℝ)) / x ^ 2)
      = (p : ℝ) * ((p : ℝ)⁻¹ * ∫ x in (p : ℝ)..(N : ℝ), Real.sin (2 * π * x / (p : ℝ)) / x ^ 2) := by
        rw [← mul_assoc, mul_inv_cancel₀ hppos.ne', one_mul]
    _ = (p : ℝ) * (1 / (p : ℝ) ^ 2 * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), sinWeight v) := by
        rw [← hsub]
    _ = 1 / (p : ℝ) * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), sinWeight v := by
        field_simp [hppos.ne']

lemma integral_card_div_sq_le (N : ℕ) (hN : 2 ≤ N) :
    (∫ X in Ioc (2 : ℝ) (N : ℝ), ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2) ≤
      ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) := by
  have hcongr : EqOn (fun X => ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2)
      (fun X => ∑ p ∈ Nat.primesLE N, (Ici (p : ℝ)).indicator (fun Y => (1 : ℝ) / Y ^ 2) X)
      (Ioc (2 : ℝ) (N : ℝ)) := by
    intro X hX
    dsimp only
    have hcard : ((Nat.primesLE ⌊X⌋₊).card : ℝ) =
        ∑ p ∈ Nat.primesLE N, if (p : ℝ) ≤ X then (1 : ℝ) else 0 := by
      rw [primesLE_floor_eq_filter (by linarith [hX.1]) hX.2]
      simp [Finset.sum_ite]
    rw [hcard, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (p : ℝ) ≤ X
    · simp [hp]
    · simp [hp]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hint : ∀ p ∈ Nat.primesLE N,
      IntegrableOn ((Ici (p : ℝ)).indicator (fun Y : ℝ => (1 : ℝ) / Y ^ 2))
        (Ioc (2 : ℝ) (N : ℝ)) volume := by
    intro p _
    have hcont : ContinuousOn (fun Y : ℝ => (1 : ℝ) / Y ^ 2) (Icc (2 : ℝ) (N : ℝ)) :=
      continuousOn_const.div (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
    exact ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  rw [MeasureTheory.integral_finsetSum (Nat.primesLE N) hint]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpN : p ≤ N := (Nat.mem_primesLE.mp hp).1
  have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp2 : 2 ≤ p := hp_prime.two_le
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici,
    MeasureTheory.setIntegral_congr_set (Ioc_inter_Ici_ae_eq hp2 hpN),
    ← intervalIntegral.integral_of_le (Nat.cast_le.mpr hpN)]
  have hftc : (∫ X in (p : ℝ)..(N : ℝ), (1 : ℝ) / X ^ 2) = 1 / (p : ℝ) - 1 / (N : ℝ) := by
    have hderiv : ∀ x ∈ uIcc (p : ℝ) (N : ℝ),
        HasDerivAt (fun t : ℝ => -(1 / t)) (1 / x ^ 2) x := by
      intro x hx
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hpN)] at hx
      have hxne : x ≠ 0 := (lt_of_lt_of_le hppos hx.1).ne'
      have h1 : HasDerivAt (fun t : ℝ => -t⁻¹) (-(-(x ^ 2)⁻¹)) x := (hasDerivAt_inv hxne).fun_neg
      simpa [one_div] using h1
    have hint_inv : IntervalIntegrable (fun t : ℝ => (1 : ℝ) / t ^ 2) volume (p : ℝ) (N : ℝ) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (Nat.cast_le.mpr hpN)]
      exact continuousOn_const.div (continuous_pow 2).continuousOn fun x hx =>
        pow_ne_zero 2 (lt_of_lt_of_le hppos hx.1).ne'
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv
    linarith
  rw [hftc]
  have : 0 ≤ 1 / (N : ℝ) := by positivity
  linarith

lemma sum_inv_primes_tail_le (N : ℕ) (hN : 2 ≤ N) :
    (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ))) - (∑ p ∈ Nat.primesLE (N / 2), (1 / (p : ℝ))) ≤ 2 := by
  have hsub : Nat.primesLE (N / 2) ⊆ Nat.primesLE N := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨le_trans hp.1 (Nat.div_le_self N 2), hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  have hbound : ∀ p ∈ Nat.primesLE N \ Nat.primesLE (N / 2), (1 / (p : ℝ)) ≤ 2 / (N : ℝ) := by
    intro p hp
    rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    have hgt : N / 2 < p := by
      by_contra hle
      exact hp.2 ⟨not_lt.mp hle, hp.1.2⟩
    have h2p : N ≤ 2 * p := by omega
    have h2pR : (N : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h2p
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.2.pos
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ hppos hNpos]
    linarith
  calc ∑ p ∈ Nat.primesLE N \ Nat.primesLE (N / 2), (1 / (p : ℝ))
      ≤ ∑ _p ∈ Nat.primesLE N \ Nat.primesLE (N / 2), (2 / (N : ℝ)) :=
        Finset.sum_le_sum hbound
    _ = ((Nat.primesLE N \ Nat.primesLE (N / 2)).card : ℝ) * (2 / (N : ℝ)) := by simp
    _ ≤ (N : ℝ) * (2 / (N : ℝ)) := by
        have hcard : (Nat.primesLE N \ Nat.primesLE (N / 2)).card ≤ N := by
          have hss : Nat.primesLE N \ Nat.primesLE (N / 2) ⊆ Finset.Icc 1 N := by
            intro p hp
            rw [Finset.mem_sdiff, Nat.mem_primesLE] at hp
            rw [Finset.mem_Icc]
            exact ⟨hp.1.2.pos, hp.1.1⟩
          calc (Nat.primesLE N \ Nat.primesLE (N / 2)).card
              ≤ (Finset.Icc 1 N).card := Finset.card_le_card hss
            _ = N := by simp
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
    _ = 2 := by
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hNne]

lemma integrableOn_imSum_div_sq (N : ℕ) (_hN : 2 ≤ N) :
    IntegrableOn (fun X => imSum X / X ^ 2) (Ioc (2 : ℝ) (N : ℝ)) volume := by
  have hcongr : EqOn (fun X => imSum X / X ^ 2)
      (fun X => ∑ p ∈ Nat.primesLE N,
        (Ici (p : ℝ)).indicator (fun Y => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2) X)
      (Ioc (2 : ℝ) (N : ℝ)) := by
    intro X hX
    dsimp only
    rw [imSum_eq, Finset.sum_div, primesLE_floor_eq_filter (by linarith [hX.1]) hX.2,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (p : ℝ) ≤ X
    · simp [hp]
    · simp [hp]
  have hint_sum : IntegrableOn (fun X => ∑ p ∈ Nat.primesLE N,
      (Ici (p : ℝ)).indicator (fun Y => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2) X)
      (Ioc (2 : ℝ) (N : ℝ)) volume := by
    refine integrable_finsetSum (Nat.primesLE N) fun p _ => ?_
    have hcont : ContinuousOn (fun Y : ℝ => Real.sin (2 * π * Y / (p : ℝ)) / Y ^ 2)
        (Icc (2 : ℝ) (N : ℝ)) := by
      refine (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _)).continuousOn.div
        (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
    exact ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  exact hint_sum.congr_fun hcongr.symm measurableSet_Ioc

lemma integrableOn_card_div_sq (N : ℕ) (_hN : 2 ≤ N) :
    IntegrableOn (fun X => ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2) (Ioc (2 : ℝ) (N : ℝ)) volume := by
  have hcongr : EqOn (fun X => ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2)
      (fun X => ∑ p ∈ Nat.primesLE N, (Ici (p : ℝ)).indicator (fun Y => (1 : ℝ) / Y ^ 2) X)
      (Ioc (2 : ℝ) (N : ℝ)) := by
    intro X hX
    dsimp only
    have hcard : ((Nat.primesLE ⌊X⌋₊).card : ℝ) =
        ∑ p ∈ Nat.primesLE N, if (p : ℝ) ≤ X then (1 : ℝ) else 0 := by
      rw [primesLE_floor_eq_filter (by linarith [hX.1]) hX.2]
      simp [Finset.sum_ite]
    rw [hcard, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : (p : ℝ) ≤ X
    · simp [hp]
    · simp [hp]
  have hint_sum : IntegrableOn (fun X => ∑ p ∈ Nat.primesLE N,
      (Ici (p : ℝ)).indicator (fun Y => (1 : ℝ) / Y ^ 2) X) (Ioc (2 : ℝ) (N : ℝ)) volume := by
    refine integrable_finsetSum (Nat.primesLE N) fun p _ => ?_
    have hcont : ContinuousOn (fun Y : ℝ => (1 : ℝ) / Y ^ 2) (Icc (2 : ℝ) (N : ℝ)) :=
      continuousOn_const.div (continuous_pow 2).continuousOn fun Y hY => pow_ne_zero 2 (by linarith [hY.1])
    exact ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator measurableSet_Ici
  exact hint_sum.congr_fun hcongr.symm measurableSet_Ioc

end

end Mo304378Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304378.main) := by
  intro hMain
  have hc0 : 0 < Mo304378Disproof.c0 := Mo304378Disproof.c0_pos
  have hlim := Metric.tendsto_atTop.mp hMain (Mo304378Disproof.c0 / 2) (half_pos hc0)
  obtain ⟨X₀, hX₀⟩ := hlim
  let M : ℕ := max 4 (⌈X₀⌉₊ + 1)
  have hM4 : 4 ≤ M := le_max_left _ _
  have hMX0 : X₀ ≤ (M : ℝ) := by
    have h1 : X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast le_trans (Nat.le_succ _) (le_max_right 4 (⌈X₀⌉₊ + 1))
    linarith
  let B : ℝ := ∫ X in Ioc (2 : ℝ) (M : ℝ), Mo304378Disproof.imSum X / X ^ 2
  have hbound_all : ∀ N : ℕ, 2 * M ≤ N →
      ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) ≤ 2 * B / Mo304378Disproof.c0 + 4 := by
    intro N hN
    have hN2 : 2 ≤ N := by omega
    have hMN : M ≤ N := by omega
    have hlower : Mo304378Disproof.c0 * (∑ p ∈ Nat.primesLE (N / 2), (1 / (p : ℝ))) ≤
        ∫ X in Ioc (2 : ℝ) (N : ℝ), Mo304378Disproof.imSum X / X ^ 2 := by
      rw [Mo304378Disproof.integral_imSum_div_sq N hN2, Finset.mul_sum]
      have hsub : Nat.primesLE (N / 2) ⊆ Nat.primesLE N := by
        intro p hp
        rw [Nat.mem_primesLE] at hp ⊢
        exact ⟨le_trans hp.1 (Nat.div_le_self N 2), hp.2⟩
      calc ∑ p ∈ Nat.primesLE (N / 2), Mo304378Disproof.c0 * (1 / (p : ℝ))
          ≤ ∑ p ∈ Nat.primesLE (N / 2),
              (1 / (p : ℝ)) * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), Mo304378Disproof.sinWeight v := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_half : p ≤ N / 2 := (Nat.mem_primesLE.mp hp).1
            have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
            have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
            have hR2 : 2 ≤ (N : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ hppos]
              have : 2 * p ≤ N := by omega
              exact_mod_cast this
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left (Mo304378Disproof.integral_sinWeight_ge_c0 hR2) (by positivity)
        _ ≤ ∑ p ∈ Nat.primesLE N,
              (1 / (p : ℝ)) * ∫ v in (1 : ℝ)..((N : ℝ) / (p : ℝ)), Mo304378Disproof.sinWeight v := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
            have hpN : p ≤ N := (Nat.mem_primesLE.mp hp).1
            have hp_prime : p.Prime := (Nat.mem_primesLE.mp hp).2
            have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
            have hR1 : 1 ≤ (N : ℝ) / (p : ℝ) := by
              rw [le_div_iff₀ hppos, one_mul]
              exact Nat.cast_le.mpr hpN
            exact mul_nonneg (by positivity) (Mo304378Disproof.integral_sinWeight_nonneg hR1)
    have hupper : (∫ X in Ioc (2 : ℝ) (N : ℝ), Mo304378Disproof.imSum X / X ^ 2) ≤
        B + (Mo304378Disproof.c0 / 2) * ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) := by
      have hunion : Ioc (2 : ℝ) (N : ℝ) = Ioc (2 : ℝ) (M : ℝ) ∪ Ioc (M : ℝ) (N : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc (by exact_mod_cast (by omega : 2 ≤ M)) (Nat.cast_le.mpr hMN)).symm
      have hdisj : Disjoint (Ioc (2 : ℝ) (M : ℝ)) (Ioc (M : ℝ) (N : ℝ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hint_all := Mo304378Disproof.integrableOn_imSum_div_sq N hN2
      have hint1 : IntegrableOn (fun X => Mo304378Disproof.imSum X / X ^ 2) (Ioc (2 : ℝ) (M : ℝ)) volume :=
        hint_all.mono_set (Set.Ioc_subset_Ioc_right (Nat.cast_le.mpr hMN))
      have hint2 : IntegrableOn (fun X => Mo304378Disproof.imSum X / X ^ 2) (Ioc (M : ℝ) (N : ℝ)) volume :=
        hint_all.mono_set (Set.Ioc_subset_Ioc_left (by exact_mod_cast (by omega : 2 ≤ M)))
      rw [hunion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hint1 hint2]
      refine add_le_add le_rfl ?_
      have hcard_int := Mo304378Disproof.integrableOn_card_div_sq N hN2
      have hcard_int2 : IntegrableOn (fun X => ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2) (Ioc (M : ℝ) (N : ℝ)) volume :=
        hcard_int.mono_set (Set.Ioc_subset_Ioc_left (by exact_mod_cast (by omega : 2 ≤ M)))
      have hpt : ∀ X ∈ Ioc (M : ℝ) (N : ℝ),
          Mo304378Disproof.imSum X / X ^ 2 ≤
            (Mo304378Disproof.c0 / 2) * (((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2) := by
        intro X hX
        have hXM : X₀ ≤ X := le_trans hMX0 hX.1.le
        have hdist := hX₀ X hXM
        rw [Real.dist_eq, sub_zero] at hdist
        have hcard_pos : 0 < ((Nat.primesLE ⌊X⌋₊).card : ℝ) := by
          have h2in : 2 ∈ Nat.primesLE ⌊X⌋₊ := by
            rw [Nat.mem_primesLE]
            refine ⟨Nat.le_floor ?_, Nat.prime_two⟩
            have hM2 : ((2 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (by omega)
            linarith [hX.1, hM2]
          exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, h2in⟩)
        have hdiv_nonneg : 0 ≤ ‖primeExponentialSum X‖ / ((Nat.primesLE ⌊X⌋₊).card : ℝ) :=
          div_nonneg (norm_nonneg _) hcard_pos.le
        rw [abs_of_nonneg hdiv_nonneg, div_lt_iff₀ hcard_pos] at hdist
        have him : Mo304378Disproof.imSum X ≤ ‖primeExponentialSum X‖ :=
          le_trans (le_abs_self _) (Complex.abs_im_le_norm _)
        have him2 : Mo304378Disproof.imSum X ≤ (Mo304378Disproof.c0 / 2) * ((Nat.primesLE ⌊X⌋₊).card : ℝ) :=
          le_trans him hdist.le
        rw [mul_div_assoc']
        exact div_le_div_of_nonneg_right him2 (sq_nonneg X)
      calc (∫ X in Ioc (M : ℝ) (N : ℝ), Mo304378Disproof.imSum X / X ^ 2)
          ≤ ∫ X in Ioc (M : ℝ) (N : ℝ), (Mo304378Disproof.c0 / 2) * (((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2) :=
            MeasureTheory.setIntegral_mono_on hint2 (hcard_int2.const_mul _) measurableSet_Ioc hpt
        _ = (Mo304378Disproof.c0 / 2) * ∫ X in Ioc (M : ℝ) (N : ℝ), ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2 :=
            MeasureTheory.integral_const_mul _ _
        _ ≤ (Mo304378Disproof.c0 / 2) * ∫ X in Ioc (2 : ℝ) (N : ℝ), ((Nat.primesLE ⌊X⌋₊).card : ℝ) / X ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (half_pos hc0).le
            exact MeasureTheory.setIntegral_mono_set hcard_int
              (Filter.Eventually.of_forall fun X => div_nonneg (Nat.cast_nonneg _) (sq_nonneg X))
              (Filter.Eventually.of_forall (Set.Ioc_subset_Ioc_left (by exact_mod_cast (by omega : 2 ≤ M))))
        _ ≤ (Mo304378Disproof.c0 / 2) * ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) :=
            mul_le_mul_of_nonneg_left (Mo304378Disproof.integral_card_div_sq_le N hN2) (half_pos hc0).le
    have htail := Mo304378Disproof.sum_inv_primes_tail_le N hN2
    have hcomb : Mo304378Disproof.c0 * (∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) - 2) ≤
        B + (Mo304378Disproof.c0 / 2) * ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) := by
      have h1 : ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) - 2 ≤ ∑ p ∈ Nat.primesLE (N / 2), (1 / (p : ℝ)) := by
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 hc0.le) (le_trans hlower hupper)
    have hmul : Mo304378Disproof.c0 * ∑ p ∈ Nat.primesLE N, (1 / (p : ℝ)) ≤
        Mo304378Disproof.c0 * (2 * B / Mo304378Disproof.c0 + 4) := by
      have heq : Mo304378Disproof.c0 * (2 * B / Mo304378Disproof.c0 + 4) =
          2 * B + 4 * Mo304378Disproof.c0 := by
        field_simp [hc0.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hc0
  have hsummable : Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
    refine summable_of_sum_le (c := 2 * B / Mo304378Disproof.c0 + 4)
      (fun p => by positivity) fun s => ?_
    let N : ℕ := max (2 * M) (s.sup (fun p : Nat.Primes => (p : ℕ)))
    have hN : 2 * M ≤ N := le_max_left _ _
    have hsub : s.image (fun p : Nat.Primes => (p : ℕ)) ⊆ Nat.primesLE N := by
      intro q hq
      rw [Finset.mem_image] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      rw [Nat.mem_primesLE]
      exact ⟨le_trans (Finset.le_sup (f := fun p : Nat.Primes => (p : ℕ)) hp) (le_max_right _ _), p.prop⟩
    have hinj : Set.InjOn (fun p : Nat.Primes => (p : ℕ)) (s : Set Nat.Primes) :=
      fun _ _ _ _ h => Subtype.ext h
    calc ∑ p ∈ s, (1 : ℝ) / (p : ℕ)
        = ∑ q ∈ s.image (fun p : Nat.Primes => (p : ℕ)), (1 : ℝ) / (q : ℝ) := by
          rw [Finset.sum_image (fun a ha b hb h => hinj ha hb h)]
      _ ≤ ∑ q ∈ Nat.primesLE N, (1 : ℝ) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ 2 * B / Mo304378Disproof.c0 + 4 := hbound_all N hN
  exact Nat.Primes.not_summable_one_div hsummable
