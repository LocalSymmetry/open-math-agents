import OMAStatements.S_mo_284601
import Mathlib

-- Proof against a statement another account has sent (pull request 119758); not merged yet.

open MeasureTheory ProbabilityTheory

lemma k284_key {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : HasLaw X (gaussianReal 0 1) P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) (g : ℝ → ENNReal) (hg : Measurable g) :
    ∫⁻ ω, g (Y ω * X ω) ∂P = ∫⁻ y, ∫⁻ x, g (y * x) ∂(gaussianReal 0 1) ∂(P.map Y) := by
  have hXm : AEMeasurable X P := hX.aemeasurable
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hXm hY).1 hind
  rw [hX.map_eq] at hmap
  have h1 : ∫⁻ ω, g (Y ω * X ω) ∂P = ∫⁻ p, g (p.2 * p.1) ∂(P.map (fun ω => (X ω, Y ω))) := by
    rw [lintegral_map' _ (hXm.prodMk hY)]
    exact (hg.comp (measurable_snd.mul measurable_fst)).aemeasurable
  rw [h1, hmap, lintegral_prod_symm']
  exact hg.comp (measurable_snd.mul measurable_fst)

lemma k284_gauss (μ : ℝ) (v : NNReal) (c : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (c * x)) ∂(gaussianReal μ v) =
      ENNReal.ofReal (Real.exp (μ * c + v * c ^ 2 / 2)) := by
  have h := mgf_gaussianReal (p := gaussianReal μ v) (X := id) (μ := μ) (v := v) (by simp) c
  simp only [mgf, id] at h
  rw [← ofReal_integral_eq_lintegral_ofReal, h]
  · exact integrable_exp_mul_gaussianReal c
  · exact Filter.Eventually.of_forall (fun x => (Real.exp_pos _).le)

lemma k284_sq : ∫ x, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero] at h
  · simpa using h
  · exact aemeasurable_id
  · simp

lemma k284_int (ν : Measure ℝ) [IsProbabilityMeasure ν] (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hm : Measurable f) (c : ℝ)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂ν = ENNReal.ofReal (Real.exp c)) :
    Integrable f ν ∧ ∫ x, f x ∂ν = Real.exp c := by
  refine ⟨⟨hm.aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf0), h]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hm.aestronglyMeasurable,
      h, ENNReal.toReal_ofReal (Real.exp_pos c).le]

/-- the law of y * x when x is standard normal and y = c with c^2 = v -/
lemma k284_scale (c : ℝ) (v : NNReal) (hc : c ^ 2 = (v : ℝ)) (f : ℝ → ENNReal) (hf : Measurable f) :
    ∫⁻ x, f (c * x) ∂(gaussianReal 0 1) = ∫⁻ z, f z ∂(gaussianReal 0 v) := by
  rw [← lintegral_map hf (measurable_const_mul c), gaussianReal_map_const_mul]
  congr 2
  · simp
  · ext; simp [hc]

lemma k284_forward {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (hX : HasLaw X (gaussianReal 0 1) P) (hY : AEMeasurable Y P)
    (hind : IndepFun X Y P) (μ : ℝ) {v : NNReal} (hv : 0 < v)
    (hlaw : HasLaw (fun ω => Y ω * X ω) (gaussianReal μ v) P) :
    μ = 0 ∧ ∀ᵐ y ∂(P.map Y), y ^ 2 = (v : ℝ) := by
  have hYX : ∀ s : ℝ, ∫⁻ y, ENNReal.ofReal (Real.exp ((s * y) ^ 2 / 2)) ∂(P.map Y) =
      ENNReal.ofReal (Real.exp (μ * s + v * s ^ 2 / 2)) := by
    intro s
    have h1 := k284_key X Y hX hY hind (fun z => ENNReal.ofReal (Real.exp (s * z))) (by fun_prop)
    have h2 : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * (Y ω * X ω))) ∂P =
        ENNReal.ofReal (Real.exp (μ * s + v * s ^ 2 / 2)) := by
      rw [← k284_gauss μ v s, ← hlaw.map_eq, lintegral_map' _ hlaw.aemeasurable]
      exact (by fun_prop : Measurable fun z : ℝ => ENNReal.ofReal (Real.exp (s * z))).aemeasurable
    rw [← h2, h1]
    refine lintegral_congr (fun y => ?_)
    have := k284_gauss 0 1 (s * y)
    simp only [zero_mul, zero_add, NNReal.coe_one, one_mul] at this
    rw [← this]
    refine lintegral_congr (fun x => ?_)
    ring_nf
  have hμ : μ = 0 := by
    have h1 := hYX 1
    have h2 := hYX (-1)
    have e : ∀ y : ℝ, (-1 * y) ^ 2 = (1 * y) ^ 2 := fun y => by ring
    simp only [e] at h2
    rw [h1, ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le,
      Real.exp_eq_exp] at h2
    linarith
  refine ⟨hμ, ?_⟩
  subst hμ
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY
  have hA := hYX (Real.sqrt 2)
  have hB := hYX 2
  have eA : ∀ y : ℝ, (Real.sqrt 2 * y) ^ 2 / 2 = y ^ 2 := fun y => by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring
  have eB : ∀ y : ℝ, (2 * y) ^ 2 / 2 = 2 * y ^ 2 := fun y => by ring
  simp only [eA, eB, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), zero_mul, zero_add] at hA hB
  have cA : (v : ℝ) * 2 / 2 = v := by ring
  have cB : (v : ℝ) * 2 ^ 2 / 2 = 2 * v := by ring
  rw [cA] at hA
  rw [cB] at hB
  obtain ⟨iA, vA⟩ := k284_int (P.map Y) (fun y => Real.exp (y ^ 2)) (fun _ => (Real.exp_pos _).le)
    (by fun_prop) _ hA
  obtain ⟨iB, vB⟩ := k284_int (P.map Y) (fun y => Real.exp (2 * y ^ 2)) (fun _ => (Real.exp_pos _).le)
    (by fun_prop) _ hB
  have hsq : ∀ y : ℝ, (Real.exp (y ^ 2) - Real.exp v) ^ 2 =
      Real.exp (2 * y ^ 2) - 2 * Real.exp v * Real.exp (y ^ 2) + Real.exp (2 * v) := by
    intro y
    have h1 : Real.exp (2 * y ^ 2) = Real.exp (y ^ 2) ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h2 : Real.exp (2 * (v:ℝ)) = Real.exp v ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    rw [h1, h2]; ring
  have hint : ∫ y, (Real.exp (y ^ 2) - Real.exp v) ^ 2 ∂(P.map Y) = 0 := by
    simp only [hsq]
    have i1 : Integrable (fun y : ℝ => Real.exp (2 * y ^ 2) - 2 * Real.exp v * Real.exp (y ^ 2))
        (P.map Y) := iB.sub (iA.const_mul _)
    have i2 : Integrable (fun y : ℝ => 2 * Real.exp v * Real.exp (y ^ 2)) (P.map Y) := iA.const_mul _
    rw [integral_add i1 (integrable_const _), integral_sub iB i2,
      integral_const_mul, vA, vB, integral_const]
    have h2 : Real.exp (2 * (v:ℝ)) = Real.exp v ^ 2 := by rw [← Real.exp_nat_mul]; push_cast; ring_nf
    simp [h2]; ring
  rw [integral_eq_zero_iff_of_nonneg (fun y => sq_nonneg _)] at hint
  · filter_upwards [hint] with y hy
    simp only [Pi.zero_apply, pow_eq_zero_iff (two_ne_zero), sub_eq_zero, Real.exp_eq_exp] at hy
    exact hy
  · have : (fun y : ℝ => (Real.exp (y ^ 2) - Real.exp v) ^ 2) =
        fun y => Real.exp (2 * y ^ 2) - 2 * Real.exp v * Real.exp (y ^ 2) + Real.exp (2 * v) := funext hsq
    rw [this]
    exact (iB.sub (iA.const_mul _)).add (integrable_const _)


lemma k284_decomp (ν : Measure ℝ) (a : ℝ) (ha : 0 < a) (hs : ν ({a, -a} : Set ℝ)ᶜ = 0) :
    ν = ν {a} • Measure.dirac a + ν {-a} • Measure.dirac (-a) := by
  have hne : a ≠ -a := by intro h; linarith
  have hpair : ν ({a, -a} : Set ℝ) = ν {a} + ν {-a} := by
    rw [Set.insert_eq, measure_union _ (measurableSet_singleton _)]
    simpa using hne
  ext t ht
  rw [← measure_inter_conull hs]
  simp only [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ ht, smul_eq_mul]
  by_cases h1 : a ∈ t <;> by_cases h2 : -a ∈ t
  · have : t ∩ {a, -a} = {a, -a} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl) <;> simp_all
    simp [this, hpair, h1, h2]
  · have : t ∩ {a, -a} = {a} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · rfl
        · exact absurd hx h2
      · rintro rfl; exact ⟨h1, Or.inl rfl⟩
    simp [this, h1, h2]
  · have : t ∩ {a, -a} = {-a} := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, rfl | rfl⟩
        · exact absurd hx h1
        · rfl
      · rintro rfl; exact ⟨h2, Or.inr rfl⟩
    simp [this, h1, h2]
  · have : t ∩ {a, -a} = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro hx (rfl | rfl)
      · exact h1 hx
      · exact h2 hx
    simp [this, h1, h2]

lemma k284_two (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : ℝ) (ha : 0 < a)
    (hae : ∀ᵐ y ∂ν, y ^ 2 = a ^ 2) (hmean : ∫ y, y ∂ν = 0) :
    ν = (1 / 2 : ENNReal) • Measure.dirac a + (1 / 2 : ENNReal) • Measure.dirac (-a) := by
  have hs : ν ({a, -a} : Set ℝ)ᶜ = 0 := by
    have hae' : ∀ᵐ y ∂ν, y ∈ ({a, -a} : Set ℝ) := by
      filter_upwards [hae] with y hy
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hy with h | h <;> simp [h]
    exact ae_iff.1 hae'
  have hd := k284_decomp ν a ha hs
  have htot : ν {a} + ν {-a} = 1 := by
    have := congrArg (fun m : Measure ℝ => m Set.univ) hd
    simp at this
    rw [← this]
  have hint : (ν {a}).toReal * a + (ν {-a}).toReal * (-a) = 0 := by
    rw [hd] at hmean
    rw [integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
      integral_dirac] at hmean
    · simpa [smul_eq_mul] using hmean
    all_goals (refine Integrable.smul_measure ?_ (measure_ne_top _ _); exact IsGaussian.integrable_fun_id)
  have hpt : ν {a} ≠ ⊤ := measure_ne_top _ _
  have hqt : ν {-a} ≠ ⊤ := measure_ne_top _ _
  have hsum : (ν {a}).toReal + (ν {-a}).toReal = 1 := by
    rw [← ENNReal.toReal_add hpt hqt, htot]; simp
  have hpq : (ν {a}).toReal = (ν {-a}).toReal := by
    have : ((ν {a}).toReal - (ν {-a}).toReal) * a = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · linarith
  have hp : ν {a} = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hpt]
    have : (ν {a}).toReal = 1 / 2 := by linarith
    rw [this, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have hq : ν {-a} = 1 / 2 := by
    rw [← ENNReal.ofReal_toReal hqt]
    have : (ν {-a}).toReal = 1 / 2 := by linarith
    rw [this, ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [hd, hp, hq]

theorem k284_main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
      [MeasureTheory.IsProbabilityMeasure P]
      (X Y : Ω → ℝ)
      (_ : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal 0 1) P)
      (_ : AEMeasurable Y P)
      (_ : ProbabilityTheory.IndepFun X Y P)
      (μ : ℝ) {v : NNReal} (_ : 0 < v),
      (ProbabilityTheory.HasLaw (fun ω => Y ω * X ω)
          (ProbabilityTheory.gaussianReal μ v) P ∧
        ProbabilityTheory.covariance (fun ω => Y ω * X ω) X P = 0) ↔
      μ = 0 ∧
        P.map Y =
          (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (Real.sqrt (v : ℝ)) +
            (1 / 2 : ENNReal) • MeasureTheory.Measure.dirac (-Real.sqrt (v : ℝ)) := by
  intro Ω _ P _ X Y hX hY hind μ v hv
  have hXm : AEMeasurable X P := hX.aemeasurable
  have EX : ∫ ω, X ω ∂P = 0 := by rw [hX.integral_eq, integral_id_gaussianReal]
  have EX2 : ∫ ω, X ω ^ 2 ∂P = 1 := by
    have := hX.integral_comp (f := fun x : ℝ => x ^ 2) (by fun_prop)
    simp only [Function.comp_def] at this
    rw [this, k284_sq]
  have hi : IndepFun Y (fun ω => X ω ^ 2) P :=
    hind.symm.comp (φ := id) (ψ := fun x : ℝ => x ^ 2) measurable_id (by fun_prop)
  have hEYX2 : ∫ ω, Y ω * X ω * X ω ∂P = (∫ ω, Y ω ∂P) * 1 := by
    rw [← EX2]
    have := hi.integral_mul_eq_mul_integral hY.aestronglyMeasurable
      ((hXm.pow_const 2).aestronglyMeasurable)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ω => ?_))
    simp only [Pi.mul_apply]; ring
  have ha : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hv)
  have hav : Real.sqrt (v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.2
  have hEY : ∫ ω, Y ω ∂P = ∫ y, y ∂(P.map Y) := (integral_map hY aestronglyMeasurable_id).symm
  have : IsProbabilityMeasure (P.map Y) := Measure.isProbabilityMeasure_map hY
  constructor
  · rintro ⟨hlaw, hcov⟩
    obtain ⟨hμ, hae⟩ := k284_forward X Y hX hY hind μ hv hlaw
    subst hμ
    refine ⟨rfl, ?_⟩
    have EYX : ∫ ω, Y ω * X ω ∂P = 0 := by rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hc : ∫ ω, Y ω * X ω * X ω ∂P = 0 := by
      simpa [covariance, EX, EYX] using hcov
    rw [hEYX2, mul_one, hEY] at hc
    refine k284_two (P.map Y) _ ha ?_ hc
    filter_upwards [hae] with y hy
    rw [hy, hav]
  · rintro ⟨rfl, hν⟩
    have hlaw : HasLaw (fun ω => Y ω * X ω) (gaussianReal 0 v) P := by
      have hm : AEMeasurable (fun ω => Y ω * X ω) P := hY.mul hXm
      refine ⟨hm, ?_⟩
      refine Measure.ext_of_lintegral _ (fun f hf => ?_)
      rw [lintegral_map' hf.aemeasurable hm, k284_key X Y hX hY hind f hf, hν,
        lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
        lintegral_dirac, k284_scale _ v hav f hf, k284_scale _ v (by rw [neg_sq, hav]) f hf,
        smul_eq_mul, ← add_mul, ENNReal.add_halves 1, one_mul]
    refine ⟨hlaw, ?_⟩
    have EYX : ∫ ω, Y ω * X ω ∂P = 0 := by rw [hlaw.integral_eq, integral_id_gaussianReal]
    have hY0 : ∫ ω, Y ω ∂P = 0 := by
      rw [hEY, hν, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
        integral_dirac]
      · simp [smul_eq_mul]
      all_goals (refine Integrable.smul_measure ?_ (by simp); exact IsGaussian.integrable_fun_id)
    simp only [covariance, EX, EYX, sub_zero]
    rw [hEYX2, hY0, zero_mul]

theorem OMA.solution : type_of% @OMA.S_mo_284601.main := by
  exact k284_main
