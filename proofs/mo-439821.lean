import OMAStatements.S_mo_439821

open scoped BigOperators
open MeasureTheory Set Filter Topology

namespace ProofMO439821

noncomputable def polyOf {N : ℕ} (v : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), v k * t ^ (k : ℕ)

noncomputable def dpolyOf {N : ℕ} (v : Fin (N + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), ((k : ℕ) : ℝ) * v k * t ^ ((k : ℕ) - 1)

lemma polyOf_smul {N : ℕ} (c : ℝ) (v : Fin (N + 1) → ℝ) (t : ℝ) :
    polyOf (c • v) t = c * polyOf v t := by
  simp [polyOf, Finset.mul_sum, mul_assoc]

lemma dpolyOf_smul {N : ℕ} (c : ℝ) (v : Fin (N + 1) → ℝ) (t : ℝ) :
    dpolyOf (c • v) t = c * dpolyOf v t := by
  simp [dpolyOf, Finset.mul_sum, mul_left_comm, mul_assoc]

lemma continuous_polyOf {N : ℕ} (v : Fin (N + 1) → ℝ) : Continuous (polyOf v) := by
  unfold polyOf
  exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow (k : ℕ))

lemma continuous_dpolyOf {N : ℕ} (v : Fin (N + 1) → ℝ) : Continuous (dpolyOf v) := by
  unfold dpolyOf
  exact continuous_finset_sum _ fun k _ => continuous_const.mul (continuous_pow ((k : ℕ) - 1))

lemma abs_polyOf_sub_le {N : ℕ} (v w : Fin (N + 1) → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    |polyOf v t - polyOf w t| ≤ ((N + 1 : ℕ) : ℝ) * ‖v - w‖ := by
  unfold polyOf
  rw [← Finset.sum_sub_distrib]
  calc |∑ k : Fin (N + 1), (v k * t ^ (k : ℕ) - w k * t ^ (k : ℕ))|
      ≤ ∑ k : Fin (N + 1), |v k * t ^ (k : ℕ) - w k * t ^ (k : ℕ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (N + 1), ‖v - w‖ := by
        refine Finset.sum_le_sum fun k _ => ?_
        have h1 : |v k * t ^ (k : ℕ) - w k * t ^ (k : ℕ)| = |v k - w k| * t ^ (k : ℕ) := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
        rw [h1]
        have hpow : t ^ (k : ℕ) ≤ 1 := pow_le_one₀ ht0 ht1
        have hv : |v k - w k| ≤ ‖v - w‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) k
        calc |v k - w k| * t ^ (k : ℕ)
            ≤ ‖v - w‖ * 1 := mul_le_mul hv hpow (pow_nonneg ht0 _) (norm_nonneg _)
          _ = ‖v - w‖ := mul_one _
    _ = ((N + 1 : ℕ) : ℝ) * ‖v - w‖ := by simp

lemma continuous_L1_polyOf (N : ℕ) :
    Continuous (fun v : Fin (N + 1) → ℝ => ∫ t in (0 : ℝ)..1, |polyOf v t|) := by
  refine Metric.continuous_iff.mpr fun v ε hε => ?_
  refine ⟨ε / ((N + 1 : ℕ) : ℝ), div_pos hε (by positivity), fun w hw => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have h1 : IntervalIntegrable (fun t => |polyOf v t|) volume 0 1 :=
    (continuous_polyOf v).abs.intervalIntegrable 0 1
  have h2 : IntervalIntegrable (fun t => |polyOf w t|) volume 0 1 :=
    (continuous_polyOf w).abs.intervalIntegrable 0 1
  rw [← intervalIntegral.integral_sub h1 h2]
  have hle : |∫ t in (0 : ℝ)..1, (|polyOf v t| - |polyOf w t|)| ≤
      ∫ t in (0 : ℝ)..1, |polyOf v t - polyOf w t| := by
    have habs := intervalIntegral.abs_integral_le_integral_abs (a := (0 : ℝ)) (b := 1)
      (μ := volume) (f := fun t => |polyOf v t| - |polyOf w t|) (by norm_num)
    refine habs.trans ?_
    refine intervalIntegral.integral_mono_on (by norm_num)
      ((h1.sub h2).abs) (((continuous_polyOf v).sub (continuous_polyOf w)).abs.intervalIntegrable 0 1) ?_
    intro t ht
    exact abs_abs_sub_abs_le_abs_sub (polyOf v t) (polyOf w t)
  have hle2 : ∫ t in (0 : ℝ)..1, |polyOf v t - polyOf w t| ≤ ((N + 1 : ℕ) : ℝ) * ‖v - w‖ := by
    have hconst : ∫ _t in (0 : ℝ)..1, ((N + 1 : ℕ) : ℝ) * ‖v - w‖ = ((N + 1 : ℕ) : ℝ) * ‖v - w‖ := by
      simp
    rw [← hconst]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((continuous_polyOf v).sub (continuous_polyOf w)).abs.intervalIntegrable 0 1)
      intervalIntegrable_const fun t ht => abs_polyOf_sub_le v w ht.1 ht.2
  have hdist : ‖v - w‖ < ε / ((N + 1 : ℕ) : ℝ) := by
    rw [dist_eq_norm, norm_sub_rev] at hw
    exact hw
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  calc |∫ t in (0 : ℝ)..1, (|polyOf v t| - |polyOf w t|)|
      ≤ ((N + 1 : ℕ) : ℝ) * ‖v - w‖ := hle.trans hle2
    _ < ((N + 1 : ℕ) : ℝ) * (ε / ((N + 1 : ℕ) : ℝ)) := mul_lt_mul_of_pos_left hdist hNpos
    _ = ε := mul_div_cancel₀ ε hNpos.ne'

lemma L1_polyOf_pos_of_ne_zero {N : ℕ} {v : Fin (N + 1) → ℝ} (hv : v ≠ 0) :
    0 < ∫ t in (0 : ℝ)..1, |polyOf v t| := by
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |polyOf v t| :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => abs_nonneg _
  rcases lt_or_eq_of_le hnn with hpos | hzero
  · exact hpos
  · exfalso
    have hall : ∀ t ∈ Icc (0 : ℝ) 1, |polyOf v t| = 0 := by
      intro t ht
      by_contra hne
      have hpos_t : 0 < |polyOf v t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      have hcont : Continuous (fun s => |polyOf v s|) := (continuous_polyOf v).abs
      obtain ⟨δ, hδpos, hball⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := t))
        (|polyOf v t| / 2) (by linarith)
      let a' := max (0 : ℝ) (t - δ / 2)
      let b' := min (1 : ℝ) (t + δ / 2)
      have hab' : a' < b' := by
        dsimp [a', b']
        rw [max_lt_iff, lt_min_iff, lt_min_iff]
        exact ⟨⟨by norm_num, by linarith [ht.1]⟩, ⟨by linarith [ht.2], by linarith⟩⟩
      have ha'0 : 0 ≤ a' := le_max_left _ _
      have hb'1 : b' ≤ 1 := min_le_left _ _
      have hval : ∀ s ∈ Icc a' b', |polyOf v t| / 2 ≤ |polyOf v s| := by
        intro s hs
        have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_lt]
          have h1 : t - δ / 2 ≤ s := le_trans (le_max_right _ _) hs.1
          have h2 : s ≤ t + δ / 2 := le_trans hs.2 (min_le_right _ _)
          constructor <;> linarith
        have := hball hdist
        rw [Real.dist_eq, abs_lt] at this
        linarith
      have hsub_int : (b' - a') * (|polyOf v t| / 2) ≤ ∫ s in a'..b', |polyOf v s| := by
        have hc : ∫ _s in a'..b', |polyOf v t| / 2 = (b' - a') * (|polyOf v t| / 2) := by
          simp [smul_eq_mul]; ring
        rw [← hc]
        exact intervalIntegral.integral_mono_on hab'.le intervalIntegrable_const
          (hcont.intervalIntegrable a' b') hval
      have hsplit1 : ∫ s in (0 : ℝ)..1, |polyOf v s| =
          (∫ s in (0 : ℝ)..a', |polyOf v s|) + (∫ s in a'..b', |polyOf v s|) +
            (∫ s in b'..1, |polyOf v s|) := by
        have h12 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable 0 a') (hcont.intervalIntegrable a' b')
        have h123 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
          (hcont.intervalIntegrable 0 b') (hcont.intervalIntegrable b' 1)
        linarith
      have h0a : 0 ≤ ∫ s in (0 : ℝ)..a', |polyOf v s| :=
        intervalIntegral.integral_nonneg ha'0 fun _ _ => abs_nonneg _
      have hb1 : 0 ≤ ∫ s in b'..1, |polyOf v s| :=
        intervalIntegral.integral_nonneg hb'1 fun _ _ => abs_nonneg _
      have hstrict : 0 < (b' - a') * (|polyOf v t| / 2) := by nlinarith
      linarith
    let P : Polynomial ℝ := ∑ k : Fin (N + 1), Polynomial.C (v k) * Polynomial.X ^ (k : ℕ)
    have hPeval : ∀ t : ℝ, P.eval t = polyOf v t := by
      intro t
      simp [P, polyOf, Polynomial.eval_finset_sum]
    have hPzero : P = 0 := by
      by_contra hPne
      have hroots : Set.Infinite {t : ℝ | P.IsRoot t} := by
        refine (Set.Icc_infinite (by norm_num : (0 : ℝ) < 1)).mono fun t ht => ?_
        rw [Set.mem_setOf_eq, Polynomial.IsRoot, hPeval t]
        exact abs_eq_zero.mp (hall t ht)
      have hfin : {t : ℝ | P.IsRoot t}.Finite := by
        have hsub : {t : ℝ | P.IsRoot t} ⊆ (P.roots.toFinset : Set ℝ) := by
          intro t ht
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hPne]
          exact ht
        exact (P.roots.toFinset.finite_toSet).subset hsub
      exact hroots hfin
    apply hv
    funext k
    have hcoeff := congrArg (fun Q : Polynomial ℝ => Q.coeff (k : ℕ)) hPzero
    simp only [P, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_zero, mul_ite, mul_one, mul_zero] at hcoeff
    rw [Finset.sum_eq_single k] at hcoeff
    · simpa using hcoeff
    · intro j _ hne
      have : (k : ℕ) ≠ (j : ℕ) := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact (h (Finset.mem_univ k)).elim

lemma poly_reverse_sobolev_unit (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Fin (N + 1) → ℝ,
      (∫ t in (0 : ℝ)..1, |dpolyOf v t|) ≤ C * ∫ t in (0 : ℝ)..1, |polyOf v t| := by
  let S : Set (Fin (N + 1) → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    let e0 : Fin (N + 1) → ℝ := fun k => if k = 0 then 1 else 0
    refine ⟨e0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    have h1 : Finset.univ.sup (fun k : Fin (N + 1) => ‖e0 k‖₊) = 1 := by
      refine le_antisymm ?_ ?_
      · refine Finset.sup_le fun k _ => ?_
        by_cases hk : k = 0 <;> simp [e0, hk]
      · exact le_trans (by simp [e0]) (Finset.le_sup (f := fun k => ‖e0 k‖₊) (Finset.mem_univ (0 : Fin (N + 1))))
    simp [h1]
  obtain ⟨v0, hv0S, hv0min⟩ := hS_comp.exists_isMinOn hS_ne (continuous_L1_polyOf N).continuousOn
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hv0S
    norm_num at hv0S
  set c0 := ∫ t in (0 : ℝ)..1, |polyOf v0 t|
  have hc0 : 0 < c0 := L1_polyOf_pos_of_ne_zero hv0_ne
  refine ⟨((N + 1 : ℕ) : ℝ) ^ 2 / c0, by positivity, fun v => ?_⟩
  by_cases hv : v = 0
  · subst hv
    simp [polyOf, dpolyOf]
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : Fin (N + 1) → ℝ := ‖v‖⁻¹ • v
    have hwS : w ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
    have hlow : c0 ≤ ∫ t in (0 : ℝ)..1, |polyOf w t| := hv0min hwS
    have hup : ∫ t in (0 : ℝ)..1, |dpolyOf w t| ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := by
      have hc : ∫ _t in (0 : ℝ)..1, ((N + 1 : ℕ) : ℝ) ^ 2 = ((N + 1 : ℕ) : ℝ) ^ 2 := by simp
      rw [← hc]
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((continuous_dpolyOf w).abs.intervalIntegrable 0 1) intervalIntegrable_const fun t ht => ?_
      unfold dpolyOf
      calc |∑ k : Fin (N + 1), ((k : ℕ) : ℝ) * w k * t ^ ((k : ℕ) - 1)|
          ≤ ∑ k : Fin (N + 1), |((k : ℕ) : ℝ) * w k * t ^ ((k : ℕ) - 1)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin (N + 1), ((N + 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hwk : |w k| ≤ 1 := by
              have h1 : ‖w k‖ ≤ ‖w‖ := norm_le_pi_norm w k
              rw [Metric.mem_sphere, dist_zero_right] at hwS
              simpa [Real.norm_eq_abs, hwS] using h1
            have hk : ((k : ℕ) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : (k : ℕ) ≤ N + 1)
            have htpow : t ^ ((k : ℕ) - 1) ≤ 1 := pow_le_one₀ ht.1 ht.2
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
              abs_of_nonneg (pow_nonneg ht.1 _)]
            calc ((k : ℕ) : ℝ) * |w k| * t ^ ((k : ℕ) - 1)
                ≤ ((N + 1 : ℕ) : ℝ) * 1 * 1 := by
                  have h1 : ((k : ℕ) : ℝ) * |w k| ≤ ((N + 1 : ℕ) : ℝ) * 1 :=
                    mul_le_mul hk hwk (abs_nonneg _) (by positivity)
                  exact mul_le_mul h1 htpow (pow_nonneg ht.1 _) (by positivity)
              _ = ((N + 1 : ℕ) : ℝ) := by ring
        _ = ((N + 1 : ℕ) : ℝ) ^ 2 := by simp [sq]; ring
    have hv_eq : v = ‖v‖ • w := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
    have hsc1 : (∫ t in (0 : ℝ)..1, |dpolyOf v t|) = ‖v‖ * ∫ t in (0 : ℝ)..1, |dpolyOf w t| := by
      have heq : (fun t => |dpolyOf v t|) = fun t => ‖v‖ * |dpolyOf w t| := by
        funext t
        conv_lhs => rw [hv_eq, dpolyOf_smul, abs_mul, abs_of_pos hnv]
      rw [heq, intervalIntegral.integral_const_mul]
    have hsc2 : (∫ t in (0 : ℝ)..1, |polyOf v t|) = ‖v‖ * ∫ t in (0 : ℝ)..1, |polyOf w t| := by
      have heq : (fun t => |polyOf v t|) = fun t => ‖v‖ * |polyOf w t| := by
        funext t
        conv_lhs => rw [hv_eq, polyOf_smul, abs_mul, abs_of_pos hnv]
      rw [heq, intervalIntegral.integral_const_mul]
    rw [hsc1, hsc2]
    have hstep : ∫ t in (0 : ℝ)..1, |dpolyOf w t| ≤
        (((N + 1 : ℕ) : ℝ) ^ 2 / c0) * ∫ t in (0 : ℝ)..1, |polyOf w t| := by
      calc ∫ t in (0 : ℝ)..1, |dpolyOf w t|
          ≤ ((N + 1 : ℕ) : ℝ) ^ 2 := hup
        _ = (((N + 1 : ℕ) : ℝ) ^ 2 / c0) * c0 := by field_simp
        _ ≤ (((N + 1 : ℕ) : ℝ) ^ 2 / c0) * ∫ t in (0 : ℝ)..1, |polyOf w t| :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
    calc ‖v‖ * ∫ t in (0 : ℝ)..1, |dpolyOf w t|
        ≤ ‖v‖ * ((((N + 1 : ℕ) : ℝ) ^ 2 / c0) * ∫ t in (0 : ℝ)..1, |polyOf w t|) :=
          mul_le_mul_of_nonneg_left hstep hnv.le
      _ = (((N + 1 : ℕ) : ℝ) ^ 2 / c0) * (‖v‖ * ∫ t in (0 : ℝ)..1, |polyOf w t|) := by ring

lemma poly_reverse_sobolev (P : Polynomial ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a b : ℝ, a < b →
      (∫ x in a..b, |(Polynomial.derivative P).eval x|) ≤
        C / (b - a) * ∫ x in a..b, |P.eval x| := by
  obtain ⟨C, hC0, hC⟩ := poly_reverse_sobolev_unit P.natDegree
  refine ⟨C, hC0, fun a b hab => ?_⟩
  let Q : Polynomial ℝ := P.comp (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a)
  have hQdeg : Q.natDegree ≤ P.natDegree := by
    refine Polynomial.natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left P.natDegree hlin).trans (by simp)
  let v : Fin (P.natDegree + 1) → ℝ := fun k => Q.coeff (k : ℕ)
  have hQeq : ∀ t : ℝ, polyOf v t = P.eval (a + (b - a) * t) := by
    intro t
    have h1 : Q.eval t = P.eval (a + (b - a) * t) := by
      simp [Q, Polynomial.eval_comp, add_comm]
    rw [← h1, Polynomial.eval_eq_sum_range' (lt_of_le_of_lt hQdeg (Nat.lt_succ_self _))]
    unfold polyOf
    dsimp [v]
    rw [Fin.sum_univ_eq_sum_range (fun k => Q.coeff k * t ^ k)]
  have hdQeq : ∀ t : ℝ, dpolyOf v t = (b - a) * (Polynomial.derivative P).eval (a + (b - a) * t) := by
    intro t
    have hderiv_poly : Polynomial.derivative Q =
        Polynomial.C (b - a) * (Polynomial.derivative P).comp
          (Polynomial.C (b - a) * Polynomial.X + Polynomial.C a) := by
      dsimp [Q]
      rw [Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
        Polynomial.derivative_C_mul, Polynomial.derivative_X, mul_one, mul_comm]
    have h1 : (Polynomial.derivative Q).eval t =
        (b - a) * (Polynomial.derivative P).eval (a + (b - a) * t) := by
      rw [hderiv_poly]
      simp [Polynomial.eval_comp, add_comm]
    rw [← h1]
    have hdQdeg : (Polynomial.derivative Q).natDegree < P.natDegree + 1 := by
      have := Polynomial.natDegree_derivative_le Q
      omega
    rw [Polynomial.eval_eq_sum_range' hdQdeg]
    have hsum : (∑ k ∈ Finset.range (P.natDegree + 1),
        (Polynomial.derivative Q).coeff k * t ^ k) =
        ∑ k : Fin (P.natDegree + 1), ((k : ℕ) : ℝ) * Q.coeff (k : ℕ) * t ^ ((k : ℕ) - 1) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ) * Q.coeff k * t ^ (k - 1))]
      rw [Finset.sum_range_succ]
      have htop : (Polynomial.derivative Q).coeff P.natDegree = 0 := by
        rw [Polynomial.coeff_derivative]
        have hgt : Q.natDegree < P.natDegree + 1 := lt_of_le_of_lt hQdeg (Nat.lt_succ_self _)
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
      rw [htop, zero_mul, add_zero, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Polynomial.coeff_derivative]
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    simpa [dpolyOf, v] using hsum.symm
  have hba : 0 < b - a := sub_pos.mpr hab
  have hint1 : (∫ t in (0 : ℝ)..1, |polyOf v t|) = (b - a)⁻¹ * ∫ x in a..b, |P.eval x| := by
    simp_rw [hQeq, show ∀ t : ℝ, a + (b - a) * t = (b - a) * t + a by intro t; ring]
    have hcomp := intervalIntegral.integral_comp_mul_add (fun x => |P.eval x|) hba.ne' a (a := (0 : ℝ)) (b := 1)
    simpa [smul_eq_mul, zero_add, mul_one, mul_zero, add_sub_cancel] using hcomp
  have hint2 : (∫ t in (0 : ℝ)..1, |dpolyOf v t|) = ∫ x in a..b, |(Polynomial.derivative P).eval x| := by
    have heq : (fun t : ℝ => |dpolyOf v t|) =
        fun t => (b - a) * |(Polynomial.derivative P).eval ((b - a) * t + a)| := by
      funext t
      rw [hdQeq t, abs_mul, abs_of_pos hba, add_comm]
    rw [heq, intervalIntegral.integral_const_mul]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun x => |(Polynomial.derivative P).eval x|) hba.ne' a (a := (0 : ℝ)) (b := 1)
    rw [hcomp]
    simp [smul_eq_mul, mul_inv_cancel_left₀ hba.ne']
  have hmain := hC v
  rw [hint1, hint2] at hmain
  calc ∫ x in a..b, |(Polynomial.derivative P).eval x|
      ≤ C * ((b - a)⁻¹ * ∫ x in a..b, |P.eval x|) := hmain
    _ = C / (b - a) * ∫ x in a..b, |P.eval x| := by ring

lemma exists_open_rect_subset {U : Set ℂ} (hU : IsOpen U)
    (hsub : Complex.ofReal '' Icc (0 : ℝ) 1 ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧
      {z : ℂ | -δ < z.re ∧ z.re < 1 + δ ∧ -δ < z.im ∧ z.im < δ} ⊆ U := by
  let K : Set ℂ := Complex.ofReal '' Icc (0 : ℝ) 1
  have hK_comp : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hcov : ∀ z ∈ K, ∃ r : ℝ, 0 < r ∧ Metric.ball z (2 * r) ⊆ U := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU z (hsub hz)
    refine ⟨ε / 2, half_pos hε, ?_⟩
    simpa [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hball
  choose r hr_pos hr_sub using hcov
  have hsubcov : ∃ s : Finset ℂ, (∀ z ∈ s, z ∈ K) ∧
      ∃ r' : ℂ → ℝ, (∀ z ∈ s, 0 < r' z ∧ Metric.ball z (2 * r' z) ⊆ U) ∧
        K ⊆ ⋃ z ∈ s, Metric.ball z (r' z) := by
    have hball_open : ∀ z : K, IsOpen (Metric.ball (z : ℂ) (r z.1 z.2)) :=
      fun _ => Metric.isOpen_ball
    have hK_cov : K ⊆ ⋃ z : K, Metric.ball (z : ℂ) (r z.1 z.2) := by
      intro z hz
      exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos z hz)⟩
    obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : K => Metric.ball (z : ℂ) (r z.1 z.2))
      hball_open hK_cov
    classical
    refine ⟨t.image Subtype.val, ?_, fun z => if hz : z ∈ K then r z hz else 1, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      exact w.2
    · intro z hz
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
      simp only [dif_pos w.2]
      exact ⟨hr_pos w.1 w.2, hr_sub w.1 w.2⟩
    · intro z hz
      have hmem := ht hz
      simp only [Set.mem_iUnion] at hmem ⊢
      obtain ⟨w, hwt, hzw⟩ := hmem
      refine ⟨w.1, Finset.mem_image_of_mem _ hwt, ?_⟩
      simpa [dif_pos w.2] using hzw
  obtain ⟨s, hsK, r', hr', hcov_s⟩ := hsubcov
  have hs_ne : s.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : (0 : ℂ) ∈ K := ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩
    have := hcov_s h0
    simp [hemp] at this
  obtain ⟨zmin, hzmin_s, hzmin⟩ := s.exists_min_image r' hs_ne
  set δ := r' zmin / 2
  have hδ : 0 < δ := half_pos (hr' zmin hzmin_s).1
  refine ⟨δ, hδ, fun z hz => ?_⟩
  rcases hz with ⟨hre1, hre2, him1, him2⟩
  let t : ℝ := max 0 (min 1 z.re)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le (by norm_num) (min_le_left _ _)
  have htK : (t : ℂ) ∈ K := ⟨t, ⟨ht0, ht1⟩, rfl⟩
  have hcov_t := hcov_s htK
  simp only [Set.mem_iUnion] at hcov_t
  obtain ⟨w, hws, htw⟩ := hcov_t
  have hdist_zt : dist z (t : ℂ) < r' w := by
    have hre_diff : |z.re - t| < δ := by
      dsimp [t]
      by_cases h0 : z.re < 0
      · have : max 0 (min 1 z.re) = 0 := max_eq_left (le_trans (min_le_right _ _) h0.le)
        rw [this, sub_zero, abs_of_neg h0]; linarith
      · by_cases h1 : 1 < z.re
        · have : max 0 (min 1 z.re) = 1 := by
            rw [min_eq_left h1.le, max_eq_right (by norm_num)]
          rw [this, abs_of_pos (by linarith)]; linarith
        · have : max 0 (min 1 z.re) = z.re := by
            rw [min_eq_right (not_lt.mp h1), max_eq_right (not_lt.mp h0)]
          rw [this, sub_self, abs_zero]; exact hδ
    have him_diff : |z.im| < δ := abs_lt.mpr ⟨him1, him2⟩
    have hnorm : ‖z - (t : ℂ)‖ ≤ |z.re - t| + |z.im| := by
      have h1 := Complex.norm_le_abs_re_add_abs_im (z - (t : ℂ))
      simpa using h1
    have hmin_le : r' zmin ≤ r' w := hzmin w hws
    have h2δ : 2 * δ = r' zmin := by dsimp [δ]; ring
    rw [dist_eq_norm]
    linarith
  have hdist_zw : dist z w < 2 * r' w := by
    have htri := dist_triangle z (t : ℂ) w
    rw [Metric.mem_ball] at htw
    linarith
  exact (hr' w hws).2 (Metric.mem_ball.mpr hdist_zw)

lemma peel_one_root {V : Set ℂ} (hV : IsOpen V) (hV_conn : IsPreconnected V)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f V)
    {z0 r : ℂ} (hz0 : z0 ∈ V) (hfz0 : f z0 ≠ 0) (hr : r ∈ V) :
    ∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g V ∧ g r ≠ 0 ∧
      ∀ z ∈ V, f z = (z - r) ^ m * g z := by
  have han : AnalyticOnNhd ℂ f V := hf.analyticOnNhd hV
  have hana : AnalyticAt ℂ f r := han r hr
  obtain ⟨p, ρ, hp⟩ := hana
  let c : ℕ → ℂ := fun k => p k (fun _ => 1)
  have hp_val : ∀ (k : ℕ) (y : ℂ), p k (fun _ => y) = y ^ k * c k := by
    intro k y
    have hsm : (fun _ : Fin k => y) = fun _ : Fin k => y • (1 : ℂ) := by
      funext _; simp
    rw [hsm, (p k).map_smul_univ]
    simp [c, smul_eq_mul]
  have hex_c : ∃ k : ℕ, c k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hev : f =ᶠ[𝓝 r] 0 := by
      have hmem : Metric.eball r ρ ∈ 𝓝 r := Metric.eball_mem_nhds r hp.r_pos
      filter_upwards [hmem] with z hz
      have hsub : z - r ∈ Metric.eball (0 : ℂ) ρ := by
        simpa [Metric.mem_eball, edist_eq_enorm_sub] using hz
      have hsum := hp.hasSum hsub
      have hz0' : (fun k => p k fun _ => z - r) = fun _ => 0 := by
        funext k; rw [hp_val, hall k, mul_zero]
      rw [hz0'] at hsum
      have hfz : f (r + (z - r)) = 0 := hsum.unique hasSum_zero
      simpa using hfz
    exact hfz0 (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn hr hev hz0)
  classical
  set n := Nat.find hex_c
  have hcn : c n ≠ 0 := Nat.find_spec hex_c
  have hc_lt : ∀ k < n, c k = 0 := fun k hk => by
    by_contra hne
    exact Nat.find_min hex_c hk hne
  have hpeel : ∀ k : ℕ,
      (∃ (m : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g V ∧ g r ≠ 0 ∧
        ∀ z ∈ V, f z = (z - r) ^ m * g z) ∨
      (∃ g : ℂ → ℂ, DifferentiableOn ℂ g V ∧ ∀ z ∈ V, f z = (z - r) ^ k * g z) := by
    intro k
    induction k with
    | zero => exact Or.inr ⟨f, hf, fun z _ => by simp⟩
    | succ k ih =>
      rcases ih with hdone | ⟨g, hg, hgeq⟩
      · exact Or.inl hdone
      · by_cases hgr : g r = 0
        · refine Or.inr ⟨dslope g r, (Complex.differentiableOn_dslope (hV.mem_nhds hr)).mpr hg,
            fun z hz => ?_⟩
          have hstep := sub_smul_dslope g r z
          rw [hgr, sub_zero, smul_eq_mul] at hstep
          rw [hgeq z hz, ← hstep, pow_succ]
          ring
        · exact Or.inl ⟨k, g, hg, hgr, hgeq⟩
  rcases hpeel (n + 1) with hdone | ⟨g, hg, hgeq⟩
  · exact hdone
  · exfalso
    obtain ⟨rV, hrV_pos, hballV⟩ := Metric.isOpen_iff.mp hV r hr
    obtain ⟨r0, hr0_pos, hr0_lt⟩ : ∃ r0 : ℝ, 0 < r0 ∧ ENNReal.ofReal r0 < ρ ∧ r0 < rV := by
      have hρ : 0 < ρ := hp.r_pos
      rcases lt_or_eq_of_le (le_top : ρ ≤ ⊤) with hfin | htop
      · refine ⟨min (ρ.toReal / 2) (rV / 2), lt_min (half_pos (ENNReal.toReal_pos hρ.ne' hfin.ne)) (half_pos hrV_pos), ?_, ?_⟩
        · calc ENNReal.ofReal (min (ρ.toReal / 2) (rV / 2))
              ≤ ENNReal.ofReal (ρ.toReal / 2) := ENNReal.ofReal_le_ofReal (min_le_left _ _)
            _ < ENNReal.ofReal ρ.toReal := ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos hρ.ne' hfin.ne) |>.mpr (half_lt_self (ENNReal.toReal_pos hρ.ne' hfin.ne))
            _ = ρ := ENNReal.ofReal_toReal hfin.ne
        · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrV_pos)
      · refine ⟨rV / 2, half_pos hrV_pos, ?_, half_lt_self hrV_pos⟩
        rw [htop]; exact ENNReal.ofReal_lt_top
    have h0_mem : ((r0 / 2 : ℝ) : ℂ) ∈ Metric.eball (0 : ℂ) ρ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hr0_pos)]
      exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (half_le_self hr0_pos.le)) hr0_lt.1
    have hsum0 : Summable (fun k => ((r0 / 2 : ℝ) : ℂ) ^ k * c k) := by
      have hs := (hp.hasSum h0_mem).summable
      refine hs.congr fun k => hp_val k ((r0 / 2 : ℝ) : ℂ)
    have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ, ‖((r0 / 2 : ℝ) : ℂ) ^ k * c k‖ ≤ B := by
      have htend : Tendsto (fun k => ‖((r0 / 2 : ℝ) : ℂ) ^ k * c k‖) atTop (nhds 0) := by
        simpa using hsum0.tendsto_atTop_zero.norm
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
      let S := (Finset.range (N0 + 1)).image (fun k => ‖((r0 / 2 : ℝ) : ℂ) ^ k * c k‖)
      refine ⟨max 1 (S.sup' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.zero_lt_succ N0))⟩ id),
        le_trans zero_le_one (le_max_left _ _), fun k => ?_⟩
      by_cases hk : k ≤ N0
      · have hmem : ‖((r0 / 2 : ℝ) : ℂ) ^ k * c k‖ ∈ S :=
          Finset.mem_image_of_mem (fun j => ‖((r0 / 2 : ℝ) : ℂ) ^ j * c j‖)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        have hle : ‖((r0 / 2 : ℝ) : ℂ) ^ k * c k‖ ≤ S.sup' _ id :=
          Finset.le_sup' (f := id) hmem
        exact le_trans hle (le_max_right _ _)
      · have h1 := hN0 k (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
        exact le_trans h1.le (le_max_left _ _)
    obtain ⟨B, hB0, hB⟩ := hbdd
    have hcont_g : ContinuousAt (fun t : ℝ => (t : ℂ) * g (r + (t : ℂ))) 0 := by
      have hg_at : ContinuousAt g r := (hg.differentiableAt (hV.mem_nhds hr)).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ => g (r + (t : ℂ))) 0 := by
        have h1 : ContinuousAt (fun t : ℝ => r + (t : ℂ)) 0 :=
          continuousAt_const.add Complex.continuous_ofReal.continuousAt
        exact ContinuousAt.comp (g := g) (f := fun t : ℝ => r + (t : ℂ)) (by simpa using hg_at) h1
      exact Complex.continuous_ofReal.continuousAt.mul hcomp
    have htend0 : Tendsto (fun t : ℝ => ‖(t : ℂ) * g (r + (t : ℂ))‖) (𝓝[>] 0) (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ => (t : ℂ) * g (r + (t : ℂ))) (𝓝[>] 0) (nhds 0) := by
        simpa using hcont_g.continuousWithinAt.tendsto
      simpa using h0.norm
    have hbound_t : ∀ t : ℝ, 0 < t → t ≤ r0 / 4 →
        ‖(t : ℂ) * g (r + (t : ℂ)) - c n‖ ≤ (2 * (2 / r0) ^ n * B) * (2 * t / r0) := by
      intro t ht0 ht4
      have ht_mem : (t : ℂ) ∈ Metric.eball (0 : ℂ) ρ := by
        rw [Metric.mem_eball, edist_dist, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos ht0]
        exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (by linarith)) hr0_lt.1
      have hrt_V : r + (t : ℂ) ∈ V := by
        refine hballV ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos ht0]
        linarith [hr0_lt.2]
      have hsum_t : HasSum (fun k => (t : ℂ) ^ k * c k) ((t : ℂ) ^ (n + 1) * g (r + (t : ℂ))) := by
        have h1 := hp.hasSum ht_mem
        rw [hgeq (r + (t : ℂ)) hrt_V, add_sub_cancel_left] at h1
        exact h1.congr_fun fun k => (hp_val k (t : ℂ)).symm
      have hsum_shift : HasSum (fun j => (t : ℂ) ^ (j + n) * c (j + n))
          ((t : ℂ) ^ (n + 1) * g (r + (t : ℂ))) := by
        have h1 := (hasSum_nat_add_iff' (f := fun k => (t : ℂ) ^ k * c k) n).mpr hsum_t
        have hzero : ∑ i ∈ Finset.range n, (t : ℂ) ^ i * c i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [hc_lt i (Finset.mem_range.mp hi), mul_zero]
        simpa [hzero] using h1
      have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
      have hsum_div : HasSum (fun j => (t : ℂ) ^ j * c (j + n)) ((t : ℂ) * g (r + (t : ℂ))) := by
        have h1 := hsum_shift.mul_left (((t : ℂ) ^ n)⁻¹)
        have hrhs : ((t : ℂ) ^ n)⁻¹ * ((t : ℂ) ^ (n + 1) * g (r + (t : ℂ))) = (t : ℂ) * g (r + (t : ℂ)) := by
          rw [pow_succ]
          field_simp
        rw [hrhs] at h1
        refine h1.congr_fun fun j => ?_
        rw [pow_add]
        field_simp
      have hsum_tail : HasSum (fun j => (t : ℂ) ^ (j + 1) * c (j + 1 + n))
          ((t : ℂ) * g (r + (t : ℂ)) - c n) := by
        have h1 := (hasSum_nat_add_iff' (f := fun j => (t : ℂ) ^ j * c (j + n)) 1).mpr hsum_div
        simpa using h1
      set q : ℝ := 2 * t / r0
      have hq0 : 0 ≤ q := by positivity
      have hq_half : q ≤ 1 / 2 := by
        dsimp [q]
        rw [div_le_div_iff₀ hr0_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hq_lt1 : q < 1 := by linarith
      have hgeom : HasSum (fun j : ℕ => ((2 / r0) ^ n * B * q) * q ^ j)
          (((2 / r0) ^ n * B * q) * (1 - q)⁻¹) :=
        (hasSum_geometric_of_lt_one hq0 hq_lt1).mul_left _
      have hpt_le : ∀ j : ℕ, ‖(t : ℂ) ^ (j + 1) * c (j + 1 + n)‖ ≤
          ((2 / r0) ^ n * B * q) * q ^ j := by
        intro j
        have hnorm_eq : ‖(t : ℂ) ^ (j + 1) * c (j + 1 + n)‖ =
            ((2 / r0) ^ n * q * q ^ j) * ‖((r0 / 2 : ℝ) : ℂ) ^ (j + 1 + n) * c (j + 1 + n)‖ := by
          rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0, abs_of_pos (half_pos hr0_pos)]
          have hpow_alg : t ^ (j + 1) = ((2 / r0) ^ n * q * q ^ j) * (r0 / 2) ^ (j + 1 + n) := by
            have hqpow : q * q ^ j = q ^ (j + 1) := (pow_succ' q j).symm
            rw [mul_assoc ((2 / r0) ^ n), hqpow, pow_add (r0 / 2) (j + 1) n]
            have h1 : (2 / r0) ^ n * (r0 / 2) ^ n = 1 := by
              rw [← mul_pow]; field_simp; simp
            have h2 : q ^ (j + 1) * (r0 / 2) ^ (j + 1) = t ^ (j + 1) := by
              rw [← mul_pow]; dsimp [q]; field_simp
            calc t ^ (j + 1) = 1 * t ^ (j + 1) := (one_mul _).symm
              _ = ((2 / r0) ^ n * (r0 / 2) ^ n) * (q ^ (j + 1) * (r0 / 2) ^ (j + 1)) := by
                  rw [h1, h2]
              _ = ((2 / r0) ^ n * q ^ (j + 1)) * ((r0 / 2) ^ (j + 1) * (r0 / 2) ^ n) := by ring
          rw [hpow_alg, mul_assoc]
        rw [hnorm_eq]
        have hfac_nn : 0 ≤ (2 / r0) ^ n * q * q ^ j := by positivity
        calc ((2 / r0) ^ n * q * q ^ j) * ‖((r0 / 2 : ℝ) : ℂ) ^ (j + 1 + n) * c (j + 1 + n)‖
            ≤ ((2 / r0) ^ n * q * q ^ j) * B := mul_le_mul_of_nonneg_left (hB (j + 1 + n)) hfac_nn
          _ = ((2 / r0) ^ n * B * q) * q ^ j := by ring
      have hnorm_sum : ‖(t : ℂ) * g (r + (t : ℂ)) - c n‖ ≤
          ((2 / r0) ^ n * B * q) * (1 - q)⁻¹ := by
        have hsumm_norm : Summable (fun j => ‖(t : ℂ) ^ (j + 1) * c (j + 1 + n)‖) :=
          hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_le
        calc ‖(t : ℂ) * g (r + (t : ℂ)) - c n‖
            = ‖∑' j, (t : ℂ) ^ (j + 1) * c (j + 1 + n)‖ := by rw [hsum_tail.tsum_eq]
          _ ≤ ∑' j, ‖(t : ℂ) ^ (j + 1) * c (j + 1 + n)‖ := norm_tsum_le_tsum_norm hsumm_norm
          _ ≤ ∑' j, ((2 / r0) ^ n * B * q) * q ^ j :=
              hsumm_norm.tsum_le_tsum hpt_le hgeom.summable
          _ = ((2 / r0) ^ n * B * q) * (1 - q)⁻¹ := hgeom.tsum_eq
      have hinv2 : (1 - q)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
        linarith
      calc ‖(t : ℂ) * g (r + (t : ℂ)) - c n‖
          ≤ ((2 / r0) ^ n * B * q) * (1 - q)⁻¹ := hnorm_sum
        _ ≤ ((2 / r0) ^ n * B * q) * 2 := mul_le_mul_of_nonneg_left hinv2 (by positivity)
        _ = (2 * (2 / r0) ^ n * B) * q := by ring
    have hcn_pos : 0 < ‖c n‖ := norm_pos_iff.mpr hcn
    have htend_rhs : Tendsto (fun t : ℝ => (2 * (2 / r0) ^ n * B) * (2 * t / r0)) (𝓝[>] 0) (nhds 0) := by
      have h1 : Tendsto (fun t : ℝ => (2 * (2 / r0) ^ n * B) * (2 * t / r0)) (𝓝 0) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => (2 * (2 / r0) ^ n * B) * (2 * t / r0)) := by fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
      exact h1.mono_left nhdsWithin_le_nhds
    have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] 0,
        ‖(t : ℂ) * g (r + (t : ℂ))‖ < ‖c n‖ / 3 ∧
        (2 * (2 / r0) ^ n * B) * (2 * t / r0) < ‖c n‖ / 3 ∧
        0 < t ∧ t ≤ r0 / 4 := by
      have h1 := htend0.eventually (Iio_mem_nhds (by linarith : 0 < ‖c n‖ / 3))
      have h2 := htend_rhs.eventually (Iio_mem_nhds (by linarith : 0 < ‖c n‖ / 3))
      have h3 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioo 0 (r0 / 4) := Ioo_mem_nhdsGT (by positivity)
      filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
      exact ⟨ht1, ht2, ht3.1, ht3.2.le⟩
    obtain ⟨t, ht1, ht2, ht3, ht4⟩ := hev_lt.exists
    have hbt := hbound_t t ht3 ht4
    have htri : ‖c n‖ ≤ ‖(t : ℂ) * g (r + (t : ℂ))‖ + ‖(t : ℂ) * g (r + (t : ℂ)) - c n‖ := by
      have := norm_sub_le ((t : ℂ) * g (r + (t : ℂ))) ((t : ℂ) * g (r + (t : ℂ)) - c n)
      simpa using this
    linarith

lemma peel_finset_roots {V : Set ℂ} (hV : IsOpen V) (hV_conn : IsPreconnected V)
    {z0 : ℂ} (hz0 : z0 ∈ V) :
    ∀ (S : Finset ℝ), (∀ r ∈ S, (r : ℂ) ∈ V) →
      ∀ (f : ℂ → ℂ), DifferentiableOn ℂ f V → f z0 ≠ 0 →
        ∃ (P : Polynomial ℝ) (h : ℂ → ℂ),
          DifferentiableOn ℂ h V ∧
          (∀ z ∈ V, f z = (P.map (algebraMap ℝ ℂ)).eval z * h z) ∧
          (∀ r ∈ S, h (r : ℂ) ≠ 0) ∧
          (∀ z ∈ V, (∀ r ∈ S, z ≠ (r : ℂ)) → (h z = 0 ↔ f z = 0)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ f hf _
    refine ⟨1, f, hf, fun z _ => by simp, fun _ h => by simp at h, fun z _ _ => Iff.rfl⟩
  | insert r s hrs ih =>
    intro hmem f hf hfz0
    have hrV : (r : ℂ) ∈ V := hmem r (Finset.mem_insert_self r s)
    obtain ⟨m, g, hg, hgr, hgeq⟩ := peel_one_root hV hV_conn hf hz0 hfz0 hrV
    have hgz0 : g z0 ≠ 0 := by
      intro h0
      have := hgeq z0 hz0
      rw [h0, mul_zero] at this
      exact hfz0 this
    obtain ⟨P0, h, hh, hheq, hh_s, hh_other⟩ :=
      ih (fun x hx => hmem x (Finset.mem_insert_of_mem hx)) g hg hgz0
    refine ⟨(Polynomial.X - Polynomial.C r) ^ m * P0, h, hh, ?_, ?_, ?_⟩
    · intro z hz
      rw [hgeq z hz, hheq z hz]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub]
      ring
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxs
      · intro h0
        have := hheq (x : ℂ) hrV
        rw [h0, mul_zero] at this
        exact hgr this
      · exact hh_s x hxs
    · intro z hz hne
      have hne_r : z ≠ (r : ℂ) := hne r (Finset.mem_insert_self r s)
      have hne_s : ∀ x ∈ s, z ≠ (x : ℂ) := fun x hx => hne x (Finset.mem_insert_of_mem hx)
      have hpow_ne : (z - (r : ℂ)) ^ m ≠ 0 := pow_ne_zero m (sub_ne_zero.mpr hne_r)
      rw [hh_other z hz hne_s, hgeq z hz, mul_eq_zero]
      simp [hpow_ne]

end ProofMO439821

theorem OMA.solution : type_of% @OMA.S_mo_439821.main := by
  intro U hU hsub f hf
  open ProofMO439821 in
  obtain ⟨δ, hδ, hrect_sub⟩ := exists_open_rect_subset hU hsub
  let V : Set ℂ := {z : ℂ | -δ < z.re ∧ z.re < 1 + δ ∧ -δ < z.im ∧ z.im < δ}
  have hV_open : IsOpen V := by
    have h1 : IsOpen {z : ℂ | -δ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 1 + δ} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | -δ < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have h4 : IsOpen {z : ℂ | z.im < δ} := isOpen_lt Complex.continuous_im continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  have hV_conv : Convex ℝ V := by
    intro z hz w hw a b ha hb hab
    rcases hz with ⟨hz1, hz2, hz3, hz4⟩
    rcases hw with ⟨hw1, hw2, hw3, hw4⟩
    simp only [V, Set.mem_setOf_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im,
      add_zero]
    by_cases ha0 : a = 0
    · subst ha0
      have hb1 : b = 1 := by linarith
      subst hb1
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hV_conn : IsPreconnected V := hV_conv.isPreconnected
  have hIcc_V : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ V := fun x hx => by
    simp only [V, Set.mem_setOf_eq, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨by linarith [hx.1], by linarith [hx.2], by linarith, hδ⟩
  have hfV : DifferentiableOn ℂ f V := hf.mono hrect_sub
  by_cases hall0 : ∀ x ∈ Icc (0 : ℝ) 1, f (x : ℂ) = 0
  · refine ⟨0, fun a b ha hab hb => ?_⟩
    have hder0 : ∀ x ∈ Ioo (0 : ℝ) 1, deriv f (x : ℂ) = 0 := by
      intro x hx
      have hfx : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
        (hfV.differentiableAt (hV_open.mem_nhds (hIcc_V x ⟨hx.1.le, hx.2.le⟩))).hasDerivAt
      have hreal : HasDerivAt (fun t : ℝ => f (t : ℂ)) (deriv f (x : ℂ)) x := hfx.comp_ofReal
      have hev : (fun t : ℝ => f (t : ℂ)) =ᶠ[𝓝 x] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
        exact hall0 t ⟨ht.1.le, ht.2.le⟩
      have h0 : HasDerivAt (fun t : ℝ => f (t : ℂ)) 0 x :=
        (hasDerivAt_const x (0 : ℂ)).congr_of_eventuallyEq hev
      exact hreal.unique h0
    have hcont_der : ContinuousOn (fun x : ℝ => ‖deriv f (x : ℂ)‖) (Icc 0 1) := by
      have hd : ContinuousOn (deriv f) V := (hfV.deriv hV_open).continuousOn
      exact (hd.comp Complex.continuous_ofReal.continuousOn fun x hx => hIcc_V x hx).norm
    have hder_all : ∀ x ∈ Icc (0 : ℝ) 1, ‖deriv f (x : ℂ)‖ = 0 := by
      intro x hx
      by_cases hxo : x ∈ Ioo (0 : ℝ) 1
      · simp [hder0 x hxo]
      · have hcl : x ∈ closure (Ioo (0 : ℝ) 1) := by
          rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
          exact hx
        have hmem : ∀ y ∈ Ioo (0 : ℝ) 1, ‖deriv f (y : ℂ)‖ = 0 := fun y hy => by simp [hder0 y hy]
        have htend := hcont_der.continuousWithinAt hx
        have hsub' : Ioo (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self
        have hlim : Tendsto (fun y : ℝ => ‖deriv f (y : ℂ)‖) (𝓝[Ioo 0 1] x) (nhds ‖deriv f (x : ℂ)‖) :=
          htend.mono_left (nhdsWithin_mono x hsub')
        have hlim0 : Tendsto (fun y : ℝ => ‖deriv f (y : ℂ)‖) (𝓝[Ioo 0 1] x) (nhds 0) :=
          tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy; exact (hmem y hy).symm)
        have hnebot : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        exact tendsto_nhds_unique hlim hlim0
    have hint0 : ∫ x in a..b, ‖deriv f (x : ℂ)‖ = 0 := by
      have heq : EqOn (fun x : ℝ => ‖deriv f (x : ℂ)‖) (fun _ => (0 : ℝ)) (uIcc a b) := by
        intro x hx
        rw [uIcc_of_le hab.le] at hx
        exact hder_all x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
      rw [intervalIntegral.integral_congr heq]
      simp
    simp [hint0]
  · push_neg at hall0
    obtain ⟨x0, hx0_mem, hx0_ne⟩ := hall0
    have han : AnalyticOnNhd ℂ f V := hfV.analyticOnNhd hV_open
    have hZ_fin : {x ∈ Icc (0 : ℝ) 1 | f (x : ℂ) = 0}.Finite := by
      have hiso : ∀ x ∈ Icc (0 : ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
          ∀ y : ℝ, |y - x| < ε → y ≠ x → f (y : ℂ) ≠ 0 := by
        intro x hx
        have hana : AnalyticAt ℂ f (x : ℂ) := han (x : ℂ) (hIcc_V x hx)
        rcases hana.eventually_eq_zero_or_eventually_ne_zero with hev0 | hevne
        · exfalso
          have h0 := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hV_conn (hIcc_V x hx) hev0
          exact hx0_ne (h0 (hIcc_V x0 hx0_mem))
        · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hevne
          obtain ⟨ε, hε, hball⟩ := hevne
          refine ⟨ε, hε, fun y hy hne => ?_⟩
          have hdist : dist (y : ℂ) (x : ℂ) < ε := by
            rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
            exact hy
          have hneC : (y : ℂ) ≠ (x : ℂ) := fun h => hne (Complex.ofReal_injective h)
          exact hball hdist hneC
      choose ε hε_pos hε_ne using hiso
      obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
        (fun x : Icc (0 : ℝ) 1 => Metric.ball (x : ℝ) (ε x.1 x.2))
        (fun _ => Metric.isOpen_ball)
        (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hε_pos x hx)⟩)
      have hsub_t : {x ∈ Icc (0 : ℝ) 1 | f (x : ℂ) = 0} ⊆ (t.image Subtype.val : Set ℝ) := by
        intro y hy
        have hmem := ht hy.1
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨w, hwt, hyw⟩ := hmem
        rw [Metric.mem_ball, Real.dist_eq] at hyw
        have hy_eq : y = w.1 := by
          by_contra hne
          exact hε_ne w.1 w.2 y hyw hne hy.2
        rw [hy_eq, Finset.mem_coe]
        exact Finset.mem_image_of_mem _ hwt
      exact (t.image Subtype.val).finite_toSet.subset hsub_t
    classical
    let Z : Finset ℝ := hZ_fin.toFinset
    have hZ_mem : ∀ r ∈ Z, (r : ℂ) ∈ V := fun r hr =>
      hIcc_V r (hZ_fin.mem_toFinset.mp hr).1
    obtain ⟨P, h, hh, hheq, hh_Z, hh_other⟩ :=
      peel_finset_roots hV_open hV_conn (hIcc_V x0 hx0_mem) Z hZ_mem f hfV hx0_ne
    have hh_ne_Icc : ∀ x ∈ Icc (0 : ℝ) 1, h (x : ℂ) ≠ 0 := by
      intro x hx
      by_cases hfx : f (x : ℂ) = 0
      · exact hh_Z x (hZ_fin.mem_toFinset.mpr ⟨hx, hfx⟩)
      · have hnotZ : ∀ r ∈ Z, (x : ℂ) ≠ (r : ℂ) := by
          intro r hr heq
          have hxr : x = r := Complex.ofReal_injective heq
          subst hxr
          exact hfx (hZ_fin.mem_toFinset.mp hr).2
        intro h0
        exact hfx ((hh_other (x : ℂ) (hIcc_V x hx) hnotZ).mp h0)
    have hcont_h : ContinuousOn (fun x : ℝ => ‖h (x : ℂ)‖) (Icc 0 1) :=
      (hh.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => hIcc_V x hx).norm
    have hcont_dh : ContinuousOn (fun x : ℝ => ‖deriv h (x : ℂ)‖) (Icc 0 1) :=
      ((hh.deriv hV_open).continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx => hIcc_V x hx).norm
    have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, by norm_num⟩
    obtain ⟨xmin, hxmin, hm_le⟩ := isCompact_Icc.exists_isMinOn hIcc_ne hcont_h
    obtain ⟨xmax, hxmax, hM_ge⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcont_h
    obtain ⟨xdmax, hxdmax, hMd_ge⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hcont_dh
    set m := ‖h (xmin : ℂ)‖
    set M := ‖h (xmax : ℂ)‖
    set M' := ‖deriv h (xdmax : ℂ)‖
    have hm_pos : 0 < m := norm_pos_iff.mpr (hh_ne_Icc xmin hxmin)
    have hM_nn : 0 ≤ M := norm_nonneg _
    have hMd_nn : 0 ≤ M' := norm_nonneg _
    obtain ⟨CP, hCP_nn, hCP⟩ := poly_reverse_sobolev P
    refine ⟨(M * CP + M') / m, fun a b ha hab hb => ?_⟩
    have hPC_eval_gen : ∀ (Q : Polynomial ℝ) (x : ℝ),
        (Q.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((Q.eval x : ℝ) : ℂ) := by
      intro Q x
      induction Q using Polynomial.induction_on' with
      | add p q ihp ihq => simp [ihp, ihq]
      | monomial n a => simp
    have hpt_low : ∀ x ∈ Icc a b, m * |P.eval x| ≤ ‖f (x : ℂ)‖ := by
      intro x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
      rw [hheq (x : ℂ) (hIcc_V x hxI), hPC_eval_gen P x, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hm_x : m ≤ ‖h (x : ℂ)‖ := hm_le hxI
      calc m * |P.eval x| = |P.eval x| * m := mul_comm _ _
        _ ≤ |P.eval x| * ‖h (x : ℂ)‖ := mul_le_mul_of_nonneg_left hm_x (abs_nonneg _)
    have hpt_up : ∀ x ∈ Icc a b,
        ‖deriv f (x : ℂ)‖ ≤ M * |(Polynomial.derivative P).eval x| + M' * |P.eval x| := by
      intro x hx
      have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans ha hx.1, le_trans hx.2 hb⟩
      have hev : f =ᶠ[𝓝 (x : ℂ)] fun z => (P.map (algebraMap ℝ ℂ)).eval z * h z := by
        filter_upwards [hV_open.mem_nhds (hIcc_V x hxI)] with z hz
        exact hheq z hz
      rw [hev.deriv_eq]
      have hdP0 := (P.map (algebraMap ℝ ℂ)).hasDerivAt (x : ℂ)
      have hdP_val : (Polynomial.derivative (P.map (algebraMap ℝ ℂ))).eval (x : ℂ) =
          (((Polynomial.derivative P).eval x : ℝ) : ℂ) := by
        rw [Polynomial.derivative_map]
        exact hPC_eval_gen (Polynomial.derivative P) x
      have hdP : HasDerivAt (fun z : ℂ => (P.map (algebraMap ℝ ℂ)).eval z)
          (((Polynomial.derivative P).eval x : ℝ) : ℂ) (x : ℂ) := by
        rwa [hdP_val] at hdP0
      have hdh : HasDerivAt h (deriv h (x : ℂ)) (x : ℂ) :=
        (hh.differentiableAt (hV_open.mem_nhds (hIcc_V x hxI))).hasDerivAt
      have hprod : HasDerivAt (fun z : ℂ => (P.map (algebraMap ℝ ℂ)).eval z * h z)
          ((((Polynomial.derivative P).eval x : ℝ) : ℂ) * h (x : ℂ) +
            (P.map (algebraMap ℝ ℂ)).eval (x : ℂ) * deriv h (x : ℂ)) (x : ℂ) :=
        hdP.mul hdh
      rw [hprod.deriv, hPC_eval_gen P x]
      calc ‖(((Polynomial.derivative P).eval x : ℝ) : ℂ) * h (x : ℂ) +
              ((P.eval x : ℝ) : ℂ) * deriv h (x : ℂ)‖
          ≤ ‖(((Polynomial.derivative P).eval x : ℝ) : ℂ) * h (x : ℂ)‖ +
              ‖((P.eval x : ℝ) : ℂ) * deriv h (x : ℂ)‖ := norm_add_le _ _
        _ = |(Polynomial.derivative P).eval x| * ‖h (x : ℂ)‖ +
              |P.eval x| * ‖deriv h (x : ℂ)‖ := by
            simp [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        _ ≤ |(Polynomial.derivative P).eval x| * M + |P.eval x| * M' := by
            have h1 := mul_le_mul_of_nonneg_left (hM_ge hxI) (abs_nonneg ((Polynomial.derivative P).eval x))
            have h2 := mul_le_mul_of_nonneg_left (hMd_ge hxI) (abs_nonneg (P.eval x))
            linarith
        _ = M * |(Polynomial.derivative P).eval x| + M' * |P.eval x| := by ring
    have hint_df : IntervalIntegrable (fun x : ℝ => ‖deriv f (x : ℂ)‖) volume a b := by
      have hcont : ContinuousOn (fun x : ℝ => ‖deriv f (x : ℂ)‖) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact ((hfV.deriv hV_open).continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx => hIcc_V x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩).norm
      exact hcont.intervalIntegrable
    have hint_f : IntervalIntegrable (fun x : ℝ => ‖f (x : ℂ)‖) volume a b := by
      have hcont : ContinuousOn (fun x : ℝ => ‖f (x : ℂ)‖) (uIcc a b) := by
        rw [uIcc_of_le hab.le]
        exact (hfV.continuousOn.comp Complex.continuous_ofReal.continuousOn
          fun x hx => hIcc_V x ⟨le_trans ha hx.1, le_trans hx.2 hb⟩).norm
      exact hcont.intervalIntegrable
    have hint_P : IntervalIntegrable (fun x : ℝ => |P.eval x|) volume a b :=
      P.continuous.abs.intervalIntegrable a b
    have hint_dP : IntervalIntegrable (fun x : ℝ => |(Polynomial.derivative P).eval x|) volume a b :=
      (Polynomial.derivative P).continuous.abs.intervalIntegrable a b
    have hI1 : (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤
        M * (∫ x in a..b, |(Polynomial.derivative P).eval x|) + M' * ∫ x in a..b, |P.eval x| := by
      have hmono := intervalIntegral.integral_mono_on hab.le hint_df
        ((hint_dP.const_mul M).add (hint_P.const_mul M')) hpt_up
      rw [intervalIntegral.integral_add (hint_dP.const_mul M) (hint_P.const_mul M'),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
      exact hmono
    have hI2 : m * (∫ x in a..b, |P.eval x|) ≤ ∫ x in a..b, ‖f (x : ℂ)‖ := by
      have hmono := intervalIntegral.integral_mono_on hab.le (hint_P.const_mul m) hint_f hpt_low
      rwa [intervalIntegral.integral_const_mul] at hmono
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hba_le : b - a ≤ 1 := by linarith
    have hP_nn : 0 ≤ ∫ x in a..b, |P.eval x| :=
      intervalIntegral.integral_nonneg hab.le fun _ _ => abs_nonneg _
    have hM'_le : M' ≤ M' / (b - a) := by
      rw [le_div_iff₀ hba_pos]
      nlinarith
    have hI3 : M * (∫ x in a..b, |(Polynomial.derivative P).eval x|) + M' * (∫ x in a..b, |P.eval x|) ≤
        (M * CP + M') / (b - a) * ∫ x in a..b, |P.eval x| := by
      have h1 := mul_le_mul_of_nonneg_left (hCP a b hab) hM_nn
      have h2 := mul_le_mul_of_nonneg_right hM'_le hP_nn
      calc M * (∫ x in a..b, |(Polynomial.derivative P).eval x|) + M' * ∫ x in a..b, |P.eval x|
          ≤ M * (CP / (b - a) * ∫ x in a..b, |P.eval x|) + (M' / (b - a)) * ∫ x in a..b, |P.eval x| :=
            add_le_add h1 h2
        _ = (M * CP + M') / (b - a) * ∫ x in a..b, |P.eval x| := by ring
    have hI4 : (M * CP + M') / (b - a) * (∫ x in a..b, |P.eval x|) ≤
        ((M * CP + M') / m) / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ := by
      have hcoef : 0 ≤ (M * CP + M') / m / (b - a) := by positivity
      calc (M * CP + M') / (b - a) * ∫ x in a..b, |P.eval x|
          = ((M * CP + M') / m) / (b - a) * (m * ∫ x in a..b, |P.eval x|) := by
            field_simp
        _ ≤ ((M * CP + M') / m) / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hI2 hcoef
    exact (hI1.trans hI3).trans hI4
