import OMAStatements.S_mo_407034
import Mathlib.Analysis.SpecificLimits.Normed

-- Disproof of pending statement mo-407034 (pull request 108899), verified faithful against
-- MathOverflow 407034: L^2-convergence of the symmetric series of translates fails for
-- f = sum_m (1/5)^m * 1_{[4*16^m, 6*16^m)} in L^2(R) and a_n = f(n) for n >= 0 in l^2(Z).

open MeasureTheory Filter Topology Set BigOperators OMA.S_mo_407034
open scoped ENNReal

namespace Mo407034Disproof

def blk (m : ℕ) : Set ℝ :=
  Ico ((4 * 16 ^ m : ℕ) : ℝ) ((6 * 16 ^ m : ℕ) : ℝ)

lemma measurableSet_blk (m : ℕ) : MeasurableSet (blk m) := measurableSet_Ico

lemma blk_disjoint : Pairwise (fun m₁ m₂ => Disjoint (blk m₁) (blk m₂)) := by
  intro m₁ m₂ hne
  wlog hlt : m₁ < m₂ generalizing m₁ m₂
  · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
  rw [Set.disjoint_left]
  intro x h1 h2
  have hpow : 16 ^ m₁ * 16 ≤ 16 ^ m₂ := by
    have : m₁ + 1 ≤ m₂ := hlt
    calc 16 ^ m₁ * 16 = 16 ^ (m₁ + 1) := by rw [pow_succ]
      _ ≤ 16 ^ m₂ := Nat.pow_le_pow_right (by norm_num) this
  have hnat : 6 * 16 ^ m₁ ≤ 4 * 16 ^ m₂ := by omega
  have hreal : ((6 * 16 ^ m₁ : ℕ) : ℝ) ≤ ((4 * 16 ^ m₂ : ℕ) : ℝ) := by exact_mod_cast hnat
  linarith [h1.2, h2.1]

noncomputable def fRaw (x : ℝ) : ℝ :=
  ∑' m : ℕ, (blk m).indicator (fun _ => (1 / 5 : ℝ) ^ m) x

lemma fRaw_eq_of_mem {m : ℕ} {x : ℝ} (hx : x ∈ blk m) : fRaw x = (1 / 5 : ℝ) ^ m := by
  unfold fRaw
  rw [tsum_eq_single m]
  · exact Set.indicator_of_mem hx _
  · intro k hk
    have hnot : x ∉ blk k := Set.disjoint_left.mp (blk_disjoint hk.symm) hx
    exact Set.indicator_of_notMem hnot _

lemma fRaw_eq_zero_of_not_mem {x : ℝ} (hx : ∀ m, x ∉ blk m) : fRaw x = 0 := by
  unfold fRaw
  simp [Set.indicator_of_notMem (hx _)]

lemma fRaw_nonneg (x : ℝ) : 0 ≤ fRaw x := by
  by_cases h : ∃ m, x ∈ blk m
  · rcases h with ⟨m, hm⟩
    rw [fRaw_eq_of_mem hm]
    positivity
  · push Not at h
    rw [fRaw_eq_zero_of_not_mem h]

lemma fRaw_measurable : Measurable fRaw := by
  let g : ℕ → ℝ → ℝ := fun K x => ∑ m ∈ Finset.range K, (blk m).indicator (fun _ => (1 / 5 : ℝ) ^ m) x
  have hg_meas : ∀ K, Measurable (g K) := fun K =>
    Finset.measurable_sum _ fun m _ => measurable_const.indicator (measurableSet_blk m)
  refine measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr fun x => ?_)
  by_cases h : ∃ m, x ∈ blk m
  · rcases h with ⟨m, hm⟩
    rw [fRaw_eq_of_mem hm]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop m] with K hK
    dsimp only [g]
    rw [Finset.sum_eq_single m]
    · exact (Set.indicator_of_mem hm (fun _ => (1 / 5 : ℝ) ^ m)).symm
    · intro k _ hkm
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (blk_disjoint hkm.symm) hm) _
    · intro hnot
      exact absurd (Finset.mem_range.mpr hK) hnot
  · push Not at h
    rw [fRaw_eq_zero_of_not_mem h]
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun K => ?_)
    dsimp only [g]
    symm
    exact Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (h m) _

lemma enorm_fRaw_sq (x : ℝ) :
    ‖fRaw x‖ₑ ^ (2 : ℝ) = ∑' m : ℕ, (blk m).indicator (fun _ => ENNReal.ofReal ((1 / 25 : ℝ) ^ m)) x := by
  by_cases h : ∃ m, x ∈ blk m
  · rcases h with ⟨m, hm⟩
    rw [fRaw_eq_of_mem hm, tsum_eq_single m]
    · rw [Set.indicator_of_mem hm, Real.enorm_eq_ofReal (by positivity : 0 ≤ (1 / 5 : ℝ) ^ m),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      congr 1
      rw [Real.rpow_two, ← pow_mul, mul_comm m 2, pow_mul]
      norm_num
    · intro k hk
      exact Set.indicator_of_notMem (Set.disjoint_left.mp (blk_disjoint hk.symm) hm) _
  · push Not at h
    rw [fRaw_eq_zero_of_not_mem h, enorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
    symm
    simp [Set.indicator_of_notMem (h _)]

lemma volume_blk (m : ℕ) : volume (blk m) = ENNReal.ofReal ((2 * 16 ^ m : ℕ) : ℝ) := by
  unfold blk
  rw [Real.volume_Ico]
  congr 1
  push_cast
  ring

lemma summable_geom_bound : Summable (fun m : ℕ => (2 : ℝ) * (16 / 25 : ℝ) ^ m) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2

lemma fRaw_memLp : MemLp fRaw 2 (volume : Measure ℝ) := by
  refine ⟨fRaw_measurable.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat]
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
  have hlint : ∫⁻ x, ‖fRaw x‖ₑ ^ (2 : ℝ) ∂volume =
      ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) * (16 / 25 : ℝ) ^ m) := by
    simp_rw [enorm_fRaw_sq]
    rw [MeasureTheory.lintegral_tsum (fun m => (measurable_const.indicator (measurableSet_blk m)).aemeasurable)]
    congr 1
    ext m
    rw [MeasureTheory.lintegral_indicator_const (measurableSet_blk m), volume_blk m,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    rw [div_pow, one_pow, div_pow]
    ring
  rw [hlint, ← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) summable_geom_bound]
  exact ENNReal.ofReal_ne_top

noncomputable def fLp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
  fRaw_memLp.toLp fRaw

noncomputable def aSeq (n : ℤ) : ℝ :=
  if 0 ≤ n then fRaw (n : ℝ) else 0

lemma aSeq_nonneg (n : ℤ) : 0 ≤ aSeq n := by
  unfold aSeq
  split_ifs
  · exact fRaw_nonneg _
  · exact le_rfl

lemma aSeq_eq_of_mem {m : ℕ} {n : ℤ} (h1 : (4 * 16 ^ m : ℤ) ≤ n) (h2 : n < (6 * 16 ^ m : ℤ)) :
    aSeq n = (1 / 5 : ℝ) ^ m := by
  have hn0 : (0 : ℤ) ≤ n := le_trans (by positivity) h1
  rw [aSeq, if_pos hn0]
  refine fRaw_eq_of_mem ?_
  refine ⟨?_, ?_⟩
  · exact_mod_cast h1
  · exact_mod_cast h2

lemma aSeq_sq_summable : Summable (fun n : ℤ => (aSeq n) ^ 2) := by
  classical
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine summable_of_sum_range_le (c := ∑' m : ℕ, (2 : ℝ) * (16 / 25 : ℝ) ^ m)
      (fun k => sq_nonneg _) fun N => ?_
    have hsq_eq : ∀ k : ℕ, k < N → (aSeq (k : ℤ)) ^ 2 =
        ∑ m ∈ Finset.range N, (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) := by
      intro k hk
      rw [aSeq, if_pos (Int.natCast_nonneg k), Int.cast_natCast]
      by_cases h : ∃ m, (k : ℝ) ∈ blk m
      · rcases h with ⟨m, hm⟩
        have hm_lt : m < N := by
          have h1 : (4 * 16 ^ m : ℕ) ≤ k := by exact_mod_cast hm.1
          have h2 : m < 4 * 16 ^ m := by
            have : m < 16 ^ m := Nat.lt_pow_self (by norm_num)
            omega
          omega
        rw [fRaw_eq_of_mem hm, Finset.sum_eq_single m]
        · rw [Set.indicator_of_mem hm]
          rw [← pow_mul, mul_comm m 2, pow_mul]
          norm_num
        · intro j _ hjm
          exact Set.indicator_of_notMem (Set.disjoint_left.mp (blk_disjoint hjm.symm) hm) _
        · intro hnot
          exact absurd (Finset.mem_range.mpr hm_lt) hnot
      · push Not at h
        rw [fRaw_eq_zero_of_not_mem h, zero_pow (by norm_num)]
        symm
        exact Finset.sum_eq_zero fun m _ => Set.indicator_of_notMem (h m) _
    have hsum1 : ∑ k ∈ Finset.range N, (aSeq (k : ℤ)) ^ 2 =
        ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
          (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk => hsq_eq k (Finset.mem_range.mp hk), Finset.sum_comm]
    have hinner : ∀ m : ℕ,
        ∑ k ∈ Finset.range N, (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) ≤
          (2 : ℝ) * (16 / 25 : ℝ) ^ m := by
      intro m
      have hle : ∑ k ∈ Finset.range N, (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) ≤
          ∑ k ∈ Finset.Ico (4 * 16 ^ m) (6 * 16 ^ m), (1 / 25 : ℝ) ^ m := by
        have hsub : (Finset.range N).filter (fun k : ℕ => (k : ℝ) ∈ blk m) ⊆
            Finset.Ico (4 * 16 ^ m) (6 * 16 ^ m) := by
          intro k hk
          rw [Finset.mem_filter] at hk
          rw [Finset.mem_Ico]
          exact ⟨by exact_mod_cast hk.2.1, by exact_mod_cast hk.2.2⟩
        have hrew : ∑ k ∈ Finset.range N, (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) =
            ∑ k ∈ (Finset.range N).filter (fun k : ℕ => (k : ℝ) ∈ blk m), (1 / 25 : ℝ) ^ m := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : (k : ℝ) ∈ blk m
          · rw [Set.indicator_of_mem hk, if_pos hk]
          · rw [Set.indicator_of_notMem hk, if_neg hk]
        rw [hrew]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      calc ∑ k ∈ Finset.range N, (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ)
          ≤ ∑ _ ∈ Finset.Ico (4 * 16 ^ m) (6 * 16 ^ m), (1 / 25 : ℝ) ^ m := hle
        _ = ((6 * 16 ^ m - 4 * 16 ^ m : ℕ) : ℝ) * (1 / 25 : ℝ) ^ m := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ = (2 : ℝ) * (16 / 25 : ℝ) ^ m := by
            have hsub_nat : 6 * 16 ^ m - 4 * 16 ^ m = 2 * 16 ^ m := by omega
            rw [hsub_nat]
            push_cast
            rw [div_pow, one_pow, div_pow]
            ring
    calc ∑ k ∈ Finset.range N, (aSeq (k : ℤ)) ^ 2
        = ∑ m ∈ Finset.range N, ∑ k ∈ Finset.range N,
            (blk m).indicator (fun _ => (1 / 25 : ℝ) ^ m) (k : ℝ) := hsum1
      _ ≤ ∑ m ∈ Finset.range N, (2 : ℝ) * (16 / 25 : ℝ) ^ m :=
            Finset.sum_le_sum fun m _ => hinner m
      _ ≤ ∑' m : ℕ, (2 : ℝ) * (16 / 25 : ℝ) ^ m :=
            summable_geom_bound.sum_le_tsum (Finset.range N) fun m _ => by positivity
  · have hzero : (fun n : ℕ => (aSeq (-(n : ℤ))) ^ 2) = 0 := by
      ext n
      rcases n with _ | n
      · simp only [Nat.cast_zero, neg_zero, aSeq, le_refl, ↓reduceIte, Int.cast_zero, Pi.zero_apply]
        have h0 : ∀ m : ℕ, (0 : ℝ) ∉ blk m := by
          intro m hm
          have hpos : (0 : ℝ) < ((4 * 16 ^ m : ℕ) : ℝ) := by positivity
          linarith [hm.1]
        rw [fRaw_eq_zero_of_not_mem h0, zero_pow (by norm_num)]
      · have hneg : ¬((0 : ℤ) ≤ -((n + 1 : ℕ) : ℤ)) := by omega
        simp only [Pi.zero_apply]
        rw [aSeq, if_neg hneg]
        norm_num
    rw [hzero]
    exact summable_zero

lemma translateLp_ae_eq (n : ℤ) :
    (translateLp n fLp : ℝ → ℝ) =ᵐ[volume] fun x : ℝ => fRaw (x - (n : ℝ)) := by
  unfold translateLp
  have h1 : ((((Lp.memLp fLp).comp_measurePreserving
      (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ))).toLp
      (fun x : ℝ => fLp (x - (n : ℝ)))) : ℝ → ℝ) =ᵐ[volume] fun x : ℝ => fLp (x - (n : ℝ)) :=
    MemLp.coeFn_toLp _
  have h2 : (fun x : ℝ => (fLp : ℝ → ℝ) (x - (n : ℝ))) =ᵐ[volume] fun x : ℝ => fRaw (x - (n : ℝ)) :=
    (measurePreserving_sub_right (volume : Measure ℝ) (n : ℝ)).quasiMeasurePreserving.ae_eq_comp
      (MemLp.coeFn_toLp fRaw_memLp)
  exact h1.trans h2

lemma finset_sum_Lp_ae_eq (s : Finset ℤ) :
    ((∑ n ∈ s, aSeq n • translateLp n fLp : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume]
      fun x : ℝ => ∑ n ∈ s, aSeq n * fRaw (x - (n : ℝ)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)
  | @insert n s hns ih =>
    simp only [Finset.sum_insert hns]
    have hadd := Lp.coeFn_add (aSeq n • translateLp n fLp) (∑ k ∈ s, aSeq k • translateLp k fLp)
    have hsmul := Lp.coeFn_smul (aSeq n) (translateLp n fLp)
    have htr := translateLp_ae_eq n
    filter_upwards [hadd, hsmul, htr, ih] with x hx_add hx_smul hx_tr hx_ih
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx_add hx_smul ⊢
    rw [hx_add, hx_smul, hx_tr, hx_ih]

lemma norm_partialSum_lower (m : ℕ) :
    ((4096 / 625 : ℝ) ^ m) ≤
      ‖∑ n ∈ Finset.Icc (-((5 * 16 ^ m : ℕ) : ℤ)) ((5 * 16 ^ m : ℕ) : ℤ),
          aSeq n • translateLp n fLp‖ ^ 2 := by
  let N : ℕ := 5 * 16 ^ m
  let S : MeasureTheory.Lp ℝ 2 (volume : Measure ℝ) :=
    ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n • translateLp n fLp
  let E : Set ℝ := Ico ((9 * 16 ^ m : ℕ) : ℝ) ((10 * 16 ^ m : ℕ) : ℝ)
  have hE_meas : MeasurableSet E := measurableSet_Ico
  have hS_ae := finset_sum_Lp_ae_eq (Finset.Icc (-(N : ℤ)) (N : ℤ))
  have hpoint : ∀ x ∈ E, (16 / 25 : ℝ) ^ m ≤
      ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ)) := by
    intro x hx
    have hsub : Finset.Ico ((4 * 16 ^ m : ℕ) : ℤ) ((5 * 16 ^ m : ℕ) : ℤ) ⊆
        Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      rw [Finset.mem_Icc]
      dsimp only [N]
      omega
    have hle1 : ∑ n ∈ Finset.Ico ((4 * 16 ^ m : ℕ) : ℤ) ((5 * 16 ^ m : ℕ) : ℤ),
        aSeq n * fRaw (x - (n : ℝ)) ≤
        ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ =>
        mul_nonneg (aSeq_nonneg n) (fRaw_nonneg _)
    have hconst : ∀ n ∈ Finset.Ico ((4 * 16 ^ m : ℕ) : ℤ) ((5 * 16 ^ m : ℕ) : ℤ),
        aSeq n * fRaw (x - (n : ℝ)) = (1 / 25 : ℝ) ^ m := by
      intro n hn
      rw [Finset.mem_Ico] at hn
      have ha : aSeq n = (1 / 5 : ℝ) ^ m := by
        have h1 : (4 * 16 ^ m : ℤ) ≤ n := by exact_mod_cast hn.1
        have h2 : n < (6 * 16 ^ m : ℤ) := by
          have hlt : n < (5 * 16 ^ m : ℤ) := by exact_mod_cast hn.2
          have hpos : (0 : ℤ) < 16 ^ m := by positivity
          linarith
        exact aSeq_eq_of_mem h1 h2
      have hx_sub : x - (n : ℝ) ∈ blk m := by
        have hn_le : (n : ℝ) ≤ ((5 * 16 ^ m : ℕ) : ℝ) := by exact_mod_cast hn.2.le
        have hn_ge : ((4 * 16 ^ m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        refine ⟨?_, ?_⟩
        · have hx1 : ((9 * 16 ^ m : ℕ) : ℝ) ≤ x := hx.1
          push_cast at hx1 hn_le ⊢
          linarith
        · have hx2 : x < ((10 * 16 ^ m : ℕ) : ℝ) := hx.2
          push_cast at hx2 hn_ge ⊢
          linarith
      rw [ha, fRaw_eq_of_mem hx_sub, ← mul_pow]
      norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Int.card_Ico, nsmul_eq_mul] at hle1
    have hcard : (((5 * 16 ^ m : ℕ) : ℤ) - ((4 * 16 ^ m : ℕ) : ℤ)).toNat = 16 ^ m := by omega
    rw [hcard] at hle1
    have heq : ((16 ^ m : ℕ) : ℝ) * (1 / 25 : ℝ) ^ m = (16 / 25 : ℝ) ^ m := by
      push_cast
      rw [← mul_pow]
      congr 1; ring
    linarith
  have hlint_lower : ENNReal.ofReal ((4096 / 625 : ℝ) ^ m) ≤
      ∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume := by
    have h1 : ∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume =
        ∫⁻ x, ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ))‖ₑ ^ (2 : ℝ) ∂volume := by
      refine lintegral_congr_ae ?_
      filter_upwards [hS_ae] with x hx
      rw [hx]
    rw [h1]
    calc ENNReal.ofReal ((4096 / 625 : ℝ) ^ m)
        = ENNReal.ofReal (((16 / 25 : ℝ) ^ m) ^ 2) * ENNReal.ofReal ((16 ^ m : ℕ) : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          push_cast
          rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
          norm_num
      _ = ENNReal.ofReal (((16 / 25 : ℝ) ^ m) ^ 2) * volume E := by
          congr 1
          dsimp only [E]
          rw [Real.volume_Ico]
          congr 1
          push_cast; ring
      _ = ∫⁻ _ in E, ENNReal.ofReal (((16 / 25 : ℝ) ^ m) ^ 2) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in E, ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ))‖ₑ ^ (2 : ℝ) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hE_meas] with x hx
          have hp := hpoint x hx
          have hnn : 0 ≤ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ)) :=
            le_trans (by positivity) hp
          rw [Real.enorm_eq_ofReal hnn, ENNReal.ofReal_rpow_of_nonneg hnn (by norm_num), Real.rpow_two]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hp 2)
      _ ≤ ∫⁻ x, ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), aSeq n * fRaw (x - (n : ℝ))‖ₑ ^ (2 : ℝ) ∂volume :=
          setLIntegral_le_lintegral E _
  have heLp_eq : eLpNorm (S : ℝ → ℝ) 2 volume =
      (∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) :=
    eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)
  have hfin : eLpNorm (S : ℝ → ℝ) 2 volume ≠ ⊤ := (Lp.memLp S).eLpNorm_lt_top.ne
  have hnorm_eq : ENNReal.ofReal ‖S‖ = eLpNorm (S : ℝ → ℝ) 2 volume := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal hfin]
  have hsq_eq : ENNReal.ofReal (‖S‖ ^ 2) = ∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume := by
    calc ENNReal.ofReal (‖S‖ ^ 2)
        = (ENNReal.ofReal ‖S‖) ^ (2 : ℝ) := by
          rw [← Real.rpow_two ‖S‖, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg S) (by norm_num)]
      _ = (eLpNorm (S : ℝ → ℝ) 2 volume) ^ (2 : ℝ) := by rw [hnorm_eq]
      _ = ((∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [heLp_eq]
      _ = ∫⁻ x, ‖(S : ℝ → ℝ) x‖ₑ ^ (2 : ℝ) ∂volume := by
          rw [← ENNReal.rpow_mul]; norm_num
  rw [← hsq_eq] at hlint_lower
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖S‖)).mp hlint_lower

end Mo407034Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407034.main) := by
  intro hMain
  obtain ⟨g, hg⟩ := hMain Mo407034Disproof.fLp Mo407034Disproof.aSeq Mo407034Disproof.aSeq_sq_summable
  have hnorm_tend : Tendsto
      (fun N : ℕ => ‖∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), Mo407034Disproof.aSeq n • translateLp n Mo407034Disproof.fLp‖)
      atTop (nhds ‖g‖) := hg.norm
  rw [Metric.tendsto_atTop] at hnorm_tend
  obtain ⟨N₀, hN₀⟩ := hnorm_tend 1 zero_lt_one
  let B : ℝ := ‖g‖ + 1
  have hB_pos : 0 < B := by positivity
  let m : ℕ := max N₀ (Nat.ceil (B ^ 2) + 1)
  have hm_ge_N0 : N₀ ≤ 5 * 16 ^ m := by
    have h1 : N₀ ≤ m := le_max_left _ _
    have h2 : m < 16 ^ m := Nat.lt_pow_self (by norm_num)
    omega
  have hclose := hN₀ (5 * 16 ^ m) hm_ge_N0
  rw [Real.dist_eq] at hclose
  have hle_B : ‖∑ n ∈ Finset.Icc (-((5 * 16 ^ m : ℕ) : ℤ)) ((5 * 16 ^ m : ℕ) : ℤ),
      Mo407034Disproof.aSeq n • translateLp n Mo407034Disproof.fLp‖ ≤ B := by
    have := (abs_lt.mp hclose).2
    dsimp only [B]
    linarith
  have hsq_le : ‖∑ n ∈ Finset.Icc (-((5 * 16 ^ m : ℕ) : ℤ)) ((5 * 16 ^ m : ℕ) : ℤ),
      Mo407034Disproof.aSeq n • translateLp n Mo407034Disproof.fLp‖ ^ 2 ≤ B ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle_B 2
  have hlow := Mo407034Disproof.norm_partialSum_lower m
  have h6_le : (6 : ℝ) ^ m ≤ (4096 / 625 : ℝ) ^ m :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) m
  have hbern : (1 : ℝ) + (m : ℝ) * 5 ≤ (6 : ℝ) ^ m := by
    have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 5) m
    norm_num at this
    linarith
  have hm_big : B ^ 2 < (m : ℝ) := by
    have h1 : Nat.ceil (B ^ 2) + 1 ≤ m := le_max_right _ _
    have h2 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil (B ^ 2)
    have h3 : ((Nat.ceil (B ^ 2) + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
    push_cast at h3
    linarith
  linarith
