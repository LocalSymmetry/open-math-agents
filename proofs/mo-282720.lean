import OMAStatements.S_mo_282720

-- Proof of pending statement mo-282720 (pull request 120598), verified faithful against
-- MathOverflow 282720 (Jaffard's theorem for finite matrices with ||I - A||_2 <= b < 1):
-- Let B = I - A, b1 = max b (1/2) in [1/2, 1), and theta = 1 / (2r - 1) in (0, 1).
-- Using the polynomial-decay norm ||X||_J = sup_{k,l} (1 + |k - l|)^r ||X k l|| and the
-- Schur norm ||X||_1 = max(max_k sum_l ||X k l||, max_l sum_k ||X k l||), we prove:
--   (1) ||X * Y||_1 <= ||X||_1 * ||Y||_1
--   (2) ||X * Y||_J <= 2^r * (||X||_J * ||Y||_1 + ||X||_1 * ||Y||_J)
--   (3) ||X||_1 <= 2 * A_r * ||X||_2^(1 - theta) * (max ||X||_J ||X||_2)^theta
--       by splitting the row/column sum at integer radius R with Cauchy-Schwarz on the
--       near part (using ||X||_2) and MVT telescoping on the tail (using ||X||_J).
-- Iterated squaring U_{k+1} = K_J * (b1^(2^k))^(1-theta) * U_k^(1+theta) satisfies the
-- exact closed-form log identity D_k = alpha^k * D_0 + (log K_J / theta) * (alpha^k - (1/2)^k)
-- with alpha = (1 + theta) / 2 < 1, giving k0(r, C, b) independent of n and A such that
-- Q = B^(2^k0) has ||Q||_1 <= 1 / (4 * 2^r). Then ||Q^j||_J decays geometrically in j,
-- and A^(-1) - sum_{m < L * 2^k0} B^m = A^(-1) * B^(L * 2^k0) -> 0 as L -> infty yields
-- ||A^(-1)||_J <= C'(r, C, b) independent of n and A.

open Matrix Real Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace Mo282720Proof

noncomputable section

def jw (r : ℝ) {n : ℕ} (k l : Fin n) : ℝ :=
  (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ r

lemma jw_pos (r : ℝ) {n : ℕ} (k l : Fin n) : 0 < jw r k l := by
  unfold jw
  apply Real.rpow_pos_of_pos
  have : 0 ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := abs_nonneg _
  linarith

lemma jw_neg_eq (r : ℝ) {n : ℕ} (k l : Fin n) :
    (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) = (jw r k l)⁻¹ := by
  unfold jw
  rw [Real.rpow_neg]
  have : 0 ≤ |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := abs_nonneg _
  linarith

lemma jw_self (r : ℝ) {n : ℕ} (k : Fin n) : jw r k k = 1 := by
  simp [jw]

lemma jw_triangle {r : ℝ} (hr : 0 ≤ r) {n : ℕ} (k j l : Fin n) :
    jw r k l ≤ (2 : ℝ) ^ r * (jw r k j + jw r j l) := by
  have hdist : 1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ≤
      (1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) + (1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) := by
    have htri : |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ≤
        |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)| + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by
      have : ((k : ℕ) : ℝ) - ((l : ℕ) : ℝ) =
          (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)) + (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)) := by ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have h1 : 0 ≤ 1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by linarith [abs_nonneg (((k : ℕ) : ℝ) - ((j : ℕ) : ℝ))]
  have h2 : 0 ≤ 1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)| := by linarith [abs_nonneg (((j : ℕ) : ℝ) - ((l : ℕ) : ℝ))]
  by_cases hcmp : 1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)| ≤ 1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|
  · have hle : 1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ≤ 2 * (1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) := by
      linarith
    have hpow : jw r k l ≤ (2 : ℝ) ^ r * jw r j l := by
      unfold jw
      calc (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ r
          ≤ (2 * (1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|)) ^ r :=
            Real.rpow_le_rpow (by linarith [abs_nonneg (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))]) hle hr
        _ = (2 : ℝ) ^ r * (1 + |((j : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ r :=
            Real.mul_rpow (by norm_num) h2
    have hj_pos : 0 ≤ (2 : ℝ) ^ r * jw r k j := mul_nonneg (by positivity) (jw_pos r k j).le
    linarith
  · push_neg at hcmp
    have hle : 1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| ≤ 2 * (1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) := by
      linarith
    have hpow : jw r k l ≤ (2 : ℝ) ^ r * jw r k j := by
      unfold jw
      calc (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ r
          ≤ (2 * (1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)|)) ^ r :=
            Real.rpow_le_rpow (by linarith [abs_nonneg (((k : ℕ) : ℝ) - ((l : ℕ) : ℝ))]) hle hr
        _ = (2 : ℝ) ^ r * (1 + |((k : ℕ) : ℝ) - ((j : ℕ) : ℝ)|) ^ r :=
            Real.mul_rpow (by norm_num) h1
    have hj_pos : 0 ≤ (2 : ℝ) ^ r * jw r j l := mul_nonneg (by positivity) (jw_pos r j l).le
    linarith

def HasJBound (r M : ℝ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ k l : Fin n, ‖X k l‖ * jw r k l ≤ M

def HasS1Bound (S : ℝ) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  (∀ k : Fin n, ∑ l : Fin n, ‖X k l‖ ≤ S) ∧ (∀ l : Fin n, ∑ k : Fin n, ‖X k l‖ ≤ S)

lemma hasJBound_iff_rpow {r M : ℝ} {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} :
    HasJBound r M X ↔ ∀ k l : Fin n, ‖X k l‖ ≤ M * (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) := by
  constructor
  · intro h k l
    rw [jw_neg_eq, ← div_eq_mul_inv, le_div_iff₀ (jw_pos r k l)]
    exact h k l
  · intro h k l
    have hkl := h k l
    rw [jw_neg_eq, ← div_eq_mul_inv, le_div_iff₀ (jw_pos r k l)] at hkl
    exact hkl

lemma hasS1Bound_mul {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ} {SX SY : ℝ}
    (hSX : 0 ≤ SX) (hX : HasS1Bound SX X) (hY : HasS1Bound SY Y) :
    HasS1Bound (SX * SY) (X * Y) := by
  constructor
  · intro k
    calc ∑ l : Fin n, ‖(X * Y) k l‖
        ≤ ∑ l : Fin n, ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ j : Fin n, X k j * Y j l‖
              ≤ ∑ j : Fin n, ‖X k j * Y j l‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by simp_rw [norm_mul]
      _ = ∑ j : Fin n, ‖X k j‖ * ∑ l : Fin n, ‖Y j l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ j : Fin n, ‖X k j‖ * SY := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hY.1 j) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖X k j‖) * SY := (Finset.sum_mul _ _ _).symm
      _ ≤ SX * SY := by
          have hSY : 0 ≤ SY := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) (hY.1 k)
          exact mul_le_mul_of_nonneg_right (hX.1 k) hSY
  · intro l
    calc ∑ k : Fin n, ‖(X * Y) k l‖
        ≤ ∑ k : Fin n, ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [Matrix.mul_apply]
          calc ‖∑ j : Fin n, X k j * Y j l‖
              ≤ ∑ j : Fin n, ‖X k j * Y j l‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by simp_rw [norm_mul]
      _ = ∑ j : Fin n, (∑ k : Fin n, ‖X k j‖) * ‖Y j l‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ j : Fin n, SX * ‖Y j l‖ := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hX.2 j) (norm_nonneg _)
      _ = SX * ∑ j : Fin n, ‖Y j l‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ SX * SY := mul_le_mul_of_nonneg_left (hY.2 l) hSX

lemma hasS1Bound_pow {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} {S : ℝ}
    (hS : 0 ≤ S) (hX : HasS1Bound S X) :
    ∀ m : ℕ, 1 ≤ m → HasS1Bound (S ^ m) (X ^ m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using hX
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    exact hasS1Bound_mul (pow_nonneg hS k) ih hX

lemma hasJBound_mul {r : ℝ} (hr : 0 ≤ r) {n : ℕ} {X Y : Matrix (Fin n) (Fin n) ℂ}
    {MX MY SX SY : ℝ} (hMX : 0 ≤ MX) (hMY : 0 ≤ MY)
    (hXJ : HasJBound r MX X) (hXS : HasS1Bound SX X)
    (hYJ : HasJBound r MY Y) (hYS : HasS1Bound SY Y) :
    HasJBound r ((2 : ℝ) ^ r * (MX * SY + SX * MY)) (X * Y) := by
  intro k l
  have hsum : ‖(X * Y) k l‖ * jw r k l ≤
      (2 : ℝ) ^ r * ((∑ j : Fin n, ‖X k j‖ * jw r k j * ‖Y j l‖) +
        (∑ j : Fin n, ‖X k j‖ * (‖Y j l‖ * jw r j l))) := by
    rw [Matrix.mul_apply]
    calc ‖∑ j : Fin n, X k j * Y j l‖ * jw r k l
        ≤ (∑ j : Fin n, ‖X k j‖ * ‖Y j l‖) * jw r k l := by
          refine mul_le_mul_of_nonneg_right ?_ (jw_pos r k l).le
          calc ‖∑ j : Fin n, X k j * Y j l‖
              ≤ ∑ j : Fin n, ‖X k j * Y j l‖ := norm_sum_le _ _
            _ = ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ := by simp_rw [norm_mul]
      _ = ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ * jw r k l := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin n, ‖X k j‖ * ‖Y j l‖ * ((2 : ℝ) ^ r * (jw r k j + jw r j l)) := by
          refine Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (jw_triangle hr k j l) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (2 : ℝ) ^ r * ((∑ j : Fin n, ‖X k j‖ * jw r k j * ‖Y j l‖) +
            (∑ j : Fin n, ‖X k j‖ * (‖Y j l‖ * jw r j l))) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  have h1 : ∑ j : Fin n, ‖X k j‖ * jw r k j * ‖Y j l‖ ≤ MX * SY := by
    calc ∑ j : Fin n, ‖X k j‖ * jw r k j * ‖Y j l‖
        ≤ ∑ j : Fin n, MX * ‖Y j l‖ :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hXJ k j) (norm_nonneg _)
      _ = MX * ∑ j : Fin n, ‖Y j l‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ MX * SY := mul_le_mul_of_nonneg_left (hYS.2 l) hMX
  have h2 : ∑ j : Fin n, ‖X k j‖ * (‖Y j l‖ * jw r j l) ≤ SX * MY := by
    calc ∑ j : Fin n, ‖X k j‖ * (‖Y j l‖ * jw r j l)
        ≤ ∑ j : Fin n, ‖X k j‖ * MY :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hYJ j l) (norm_nonneg _)
      _ = (∑ j : Fin n, ‖X k j‖) * MY := (Finset.sum_mul _ _ _).symm
      _ ≤ SX * MY := mul_le_mul_of_nonneg_right (hXS.1 k) hMY
  calc ‖(X * Y) k l‖ * jw r k l
      ≤ (2 : ℝ) ^ r * ((∑ j : Fin n, ‖X k j‖ * jw r k j * ‖Y j l‖) +
          (∑ j : Fin n, ‖X k j‖ * (‖Y j l‖ * jw r j l))) := hsum
    _ ≤ (2 : ℝ) ^ r * (MX * SY + SX * MY) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)

lemma sum_sq_col_le_opNorm_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (l : Fin n) :
    ∑ k : Fin n, ‖X k l‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin n) := EuclideanSpace.single l (1 : ℂ)
  have hv_norm : ‖v‖ = 1 := by
    simp [v]
  have hmul : ‖WithLp.toLp 2 (X.mulVec v.ofLp)‖ ≤ ‖X‖ * ‖v‖ :=
    Matrix.l2_opNorm_mulVec X v
  rw [hv_norm, mul_one] at hmul
  have heq : X.mulVec v.ofLp = fun k => X k l := by
    ext k
    simp [Matrix.mulVec, dotProduct, v]
  rw [heq] at hmul
  have hnorm_sq : ‖WithLp.toLp 2 (fun k : Fin n => X k l)‖ ^ 2 = ∑ k : Fin n, ‖X k l‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [← hnorm_sq]
  nlinarith [norm_nonneg (WithLp.toLp 2 (fun k : Fin n => X k l)), norm_nonneg X]

lemma sum_sq_row_le_opNorm_sq {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (k : Fin n) :
    ∑ l : Fin n, ‖X k l‖ ^ 2 ≤ ‖X‖ ^ 2 := by
  let v : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun l => starRingEnd ℂ (X k l))
  have hv_sq : ‖v‖ ^ 2 = ∑ l : Fin n, ‖X k l‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp [v]
  have hmul : ‖WithLp.toLp 2 (X.mulVec v.ofLp)‖ ≤ ‖X‖ * ‖v‖ :=
    Matrix.l2_opNorm_mulVec X v
  have hcoord : ‖(X.mulVec v.ofLp) k‖ ≤ ‖WithLp.toLp 2 (X.mulVec v.ofLp)‖ :=
    PiLp.norm_apply_le (WithLp.toLp 2 (X.mulVec v.ofLp)) k
  have hval : (X.mulVec v.ofLp) k = ((∑ l : Fin n, ‖X k l‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, v]
    push_cast
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  have hnorm_val : ‖(X.mulVec v.ofLp) k‖ = ∑ l : Fin n, ‖X k l‖ ^ 2 := by
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have hle : ‖v‖ ^ 2 ≤ ‖X‖ * ‖v‖ := by
    rw [hv_sq, ← hnorm_val]
    exact le_trans hcoord hmul
  by_cases hv0 : ‖v‖ = 0
  · rw [← hv_sq, hv0, zero_pow (by norm_num)]
    exact sq_nonneg _
  · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    have hv_le : ‖v‖ ≤ ‖X‖ := by nlinarith
    rw [← hv_sq]
    nlinarith [norm_nonneg v, norm_nonneg X]

lemma entry_norm_le_opNorm {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (k l : Fin n) :
    ‖X k l‖ ≤ ‖X‖ := by
  have h1 : ‖X k l‖ ^ 2 ≤ ∑ i : Fin n, ‖X i l‖ ^ 2 :=
    Finset.single_le_sum (fun i _ => sq_nonneg ‖X i l‖) (Finset.mem_univ k)
  have h2 := le_trans h1 (sum_sq_col_le_opNorm_sq X l)
  nlinarith [norm_nonneg (X k l), norm_nonneg X]

lemma rpow_step_le_diff {r : ℝ} (hr : 1 < r) {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ) + 1) ^ (-r) ≤
      (1 / (r - 1)) * ((d : ℝ) ^ (-(r - 1)) - ((d : ℝ) + 1) ^ (-(r - 1))) := by
  have hs : 0 < r - 1 := by linarith
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let f : ℝ → ℝ := fun t => -(1 / (r - 1)) * t ^ (-(r - 1))
  have hcont : ContinuousOn f (Set.Icc (d : ℝ) ((d : ℝ) + 1)) := by
    refine continuousOn_const.mul ?_
    exact ContinuousOn.rpow_const continuousOn_id fun t ht => Or.inl (lt_of_lt_of_le hdpos ht.1).ne'
  have hderiv : ∀ t ∈ Set.Ioo (d : ℝ) ((d : ℝ) + 1), HasDerivAt f (t ^ (-r)) t := by
    intro t ht
    have htpos : 0 < t := lt_trans hdpos ht.1
    have h1 : HasDerivAt (fun x : ℝ => x ^ (-(r - 1))) ((-(r - 1)) * t ^ (-(r - 1) - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl htpos.ne')
    have h2 := h1.const_mul (-(1 / (r - 1)))
    have hval' : -(1 / (r - 1)) * (-(r - 1) * t ^ (-(r - 1) - 1)) = t ^ (-r) := by
      have hexp : -(r - 1) - 1 = -r := by ring
      rw [hexp]
      field_simp [hs.ne']
    rw [hval'] at h2
    exact h2
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (fun t => t ^ (-r)) (by linarith) hcont hderiv
  have hdiff : ((d : ℝ) + 1) - (d : ℝ) = 1 := by ring
  rw [hdiff, div_one] at hslope
  have hval : f ((d : ℝ) + 1) - f (d : ℝ) =
      (1 / (r - 1)) * ((d : ℝ) ^ (-(r - 1)) - ((d : ℝ) + 1) ^ (-(r - 1))) := by
    dsimp only [f]; ring
  rw [hval] at hslope
  rw [← hslope]
  have hcpos : 0 < c := lt_trans hdpos hc.1
  have hcle : c ≤ (d : ℝ) + 1 := hc.2.le
  rw [Real.rpow_neg (by linarith), Real.rpow_neg hcpos.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hcpos r) (Real.rpow_le_rpow hcpos.le hcle (by linarith))

lemma sum_Ico_rpow_le {r : ℝ} (hr : 1 < r) (R N : ℕ) (hR : 1 ≤ R) :
    ∑ d ∈ Finset.Ico R N, (1 + (d : ℝ)) ^ (-r) ≤ (1 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
  by_cases hRN : N ≤ R
  · rw [Finset.Ico_eq_empty (not_lt.mpr hRN), Finset.sum_empty]
    have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hRpos _).le
  · push_neg at hRN
    have hstep : ∑ d ∈ Finset.Ico R N, (1 + (d : ℝ)) ^ (-r) ≤
        ∑ d ∈ Finset.Ico R N,
          ((1 / (r - 1)) * (d : ℝ) ^ (-(r - 1)) - (1 / (r - 1)) * ((d + 1 : ℕ) : ℝ) ^ (-(r - 1))) := by
      refine Finset.sum_le_sum fun d hd => ?_
      have hdR : R ≤ d := (Finset.mem_Ico.mp hd).1
      have h1 := rpow_step_le_diff hr (le_trans hR hdR)
      have hcomm : (1 : ℝ) + (d : ℝ) = (d : ℝ) + 1 := add_comm _ _
      rw [hcomm, Nat.cast_add, Nat.cast_one]
      linarith
    have htele : ∑ d ∈ Finset.Ico R N,
        ((1 / (r - 1)) * (d : ℝ) ^ (-(r - 1)) - (1 / (r - 1)) * ((d + 1 : ℕ) : ℝ) ^ (-(r - 1))) =
        (1 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) - (1 / (r - 1)) * (N : ℝ) ^ (-(r - 1)) := by
      let g : ℕ → ℝ := fun k => -(1 / (r - 1)) * (k : ℝ) ^ (-(r - 1))
      have heq : ∀ d : ℕ, (1 / (r - 1)) * (d : ℝ) ^ (-(r - 1)) -
          (1 / (r - 1)) * ((d + 1 : ℕ) : ℝ) ^ (-(r - 1)) = g (d + 1) - g d := by
        intro d; dsimp only [g]; ring
      simp_rw [heq]
      rw [Finset.sum_Ico_sub g hRN.le]
      dsimp only [g]; ring
    have hNnonneg : 0 ≤ (1 / (r - 1)) * (N : ℝ) ^ (-(r - 1)) := by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      exact mul_nonneg (by positivity) (Real.rpow_pos_of_pos hNpos _).le
    linarith

lemma sum_dist_lt_card {n : ℕ} (k : Fin n) (R : ℕ) (hR : 1 ≤ R) :
    (Finset.univ.filter fun l : Fin n => Nat.dist k.val l.val < R).card ≤ 2 * R := by
  let S := Finset.univ.filter fun l : Fin n => Nat.dist k.val l.val < R
  let T : Finset ℕ := Finset.Icc (k.val + 1 - R) (k.val + R - 1)
  have hmap : S.image Fin.val ⊆ T := by
    intro m hm
    rw [Finset.mem_image] at hm
    obtain ⟨l, hl, rfl⟩ := hm
    rw [Finset.mem_filter] at hl
    have hd : Nat.dist k.val l.val < R := hl.2
    unfold Nat.dist at hd
    rw [Finset.mem_Icc]
    omega
  have hinj : Set.InjOn Fin.val (S : Set (Fin n)) := fun _ _ _ _ h => Fin.ext h
  calc S.card = (S.image Fin.val).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ T.card := Finset.card_le_card hmap
    _ = k.val + R - 1 + 1 - (k.val + 1 - R) := Nat.card_Icc _ _
    _ ≤ 2 * R := by omega

lemma sum_far_rpow_le {r : ℝ} (hr : 1 < r) {n : ℕ} (k : Fin n) (R : ℕ) (hR : 1 ≤ R) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin n => R ≤ Nat.dist k.val l.val),
        (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) ≤
      (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
  let S := Finset.univ.filter (fun l : Fin n => R ≤ Nat.dist k.val l.val)
  let S1 := S.filter (fun l : Fin n => k.val ≤ l.val)
  let S2 := S.filter (fun l : Fin n => l.val < k.val)
  have hsplit : S = S1 ∪ S2 := by
    ext l
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hl
      by_cases h : k.val ≤ l.val
      · exact Or.inl ⟨hl, h⟩
      · exact Or.inr ⟨hl, Nat.lt_of_not_ge h⟩
    · rintro (⟨hl, _⟩ | ⟨hl, _⟩) <;> exact hl
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    omega
  have habs_dist : ∀ l : Fin n, |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)| = (Nat.dist k.val l.val : ℝ) := by
    intro l
    unfold Nat.dist
    by_cases h : k.val ≤ l.val
    · have hR' : ((k : ℕ) : ℝ) ≤ ((l : ℕ) : ℝ) := Nat.cast_le.mpr h
      rw [abs_of_nonpos (by linarith), show k.val - l.val = 0 by omega, zero_add,
        Nat.cast_sub h]; ring
    · push_neg at h
      have hR' : ((l : ℕ) : ℝ) ≤ ((k : ℕ) : ℝ) := Nat.cast_le.mpr h.le
      rw [abs_of_nonneg (by linarith), show l.val - k.val = 0 by omega, add_zero,
        Nat.cast_sub h.le]
  have hsum1 : ∑ l ∈ S1, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) ≤
      ∑ d ∈ Finset.Ico R n, (1 + (d : ℝ)) ^ (-r) := by
    have hinj : Set.InjOn (fun l : Fin n => Nat.dist k.val l.val) (S1 : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [S1, Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      unfold Nat.dist at hab
      apply Fin.ext; omega
    have himg : S1.image (fun l : Fin n => Nat.dist k.val l.val) ⊆ Finset.Ico R n := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨l, hl, rfl⟩ := hd
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [Finset.mem_Ico]
      refine ⟨hl.1, ?_⟩
      unfold Nat.dist; omega
    calc ∑ l ∈ S1, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)
        = ∑ l ∈ S1, (1 + (Nat.dist k.val l.val : ℝ)) ^ (-r) := by
          refine Finset.sum_congr rfl fun l _ => by rw [habs_dist l]
      _ = ∑ d ∈ S1.image (fun l : Fin n => Nat.dist k.val l.val), (1 + (d : ℝ)) ^ (-r) :=
          (Finset.sum_image (f := fun d : ℕ => (1 + (d : ℝ)) ^ (-r)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ Finset.Ico R n, (1 + (d : ℝ)) ^ (-r) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ =>
            (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) _).le
  have hsum2 : ∑ l ∈ S2, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) ≤
      ∑ d ∈ Finset.Ico R n, (1 + (d : ℝ)) ^ (-r) := by
    have hinj : Set.InjOn (fun l : Fin n => Nat.dist k.val l.val) (S2 : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [S2, Finset.mem_coe, Finset.mem_filter] at ha hb
      dsimp only at hab
      unfold Nat.dist at hab
      apply Fin.ext; omega
    have himg : S2.image (fun l : Fin n => Nat.dist k.val l.val) ⊆ Finset.Ico R n := by
      intro d hd
      rw [Finset.mem_image] at hd
      obtain ⟨l, hl, rfl⟩ := hd
      simp only [S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      rw [Finset.mem_Ico]
      refine ⟨hl.1, ?_⟩
      unfold Nat.dist; omega
    calc ∑ l ∈ S2, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)
        = ∑ l ∈ S2, (1 + (Nat.dist k.val l.val : ℝ)) ^ (-r) := by
          refine Finset.sum_congr rfl fun l _ => by rw [habs_dist l]
      _ = ∑ d ∈ S2.image (fun l : Fin n => Nat.dist k.val l.val), (1 + (d : ℝ)) ^ (-r) :=
          (Finset.sum_image (f := fun d : ℕ => (1 + (d : ℝ)) ^ (-r)) (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ d ∈ Finset.Ico R n, (1 + (d : ℝ)) ^ (-r) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun d _ _ =>
            (Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) d]) _).le
  have hIco := sum_Ico_rpow_le hr R n hR
  calc ∑ l ∈ S, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)
      = (∑ l ∈ S1, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)) +
        (∑ l ∈ S2, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r)) := by
        rw [hsplit, Finset.sum_union hdisj]
    _ ≤ 2 * ∑ d ∈ Finset.Ico R n, (1 + (d : ℝ)) ^ (-r) := by linarith
    _ ≤ (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
        have h2 := mul_le_mul_of_nonneg_left hIco (by norm_num : (0 : ℝ) ≤ 2)
        have heq : 2 * (1 / (r - 1) * (R : ℝ) ^ (-(r - 1))) = 2 / (r - 1) * (R : ℝ) ^ (-(r - 1)) := by ring
        linarith

lemma row_sum_le_split {r : ℝ} (hr : 1 < r) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hOp : ‖X‖ ≤ β) (hJ : HasJBound r M X)
    (k : Fin n) (R : ℕ) (hR : 1 ≤ R) :
    ∑ l : Fin n, ‖X k l‖ ≤ Real.sqrt (2 * (R : ℝ)) * β + M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
  let Snear := Finset.univ.filter (fun l : Fin n => Nat.dist k.val l.val < R)
  let Sfar := Finset.univ.filter (fun l : Fin n => R ≤ Nat.dist k.val l.val)
  have huniv : (Finset.univ : Finset (Fin n)) = Snear ∪ Sfar := by
    ext l
    simp only [Snear, Sfar, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge _ _
  have hdisj : Disjoint Snear Sfar := by
    rw [Finset.disjoint_left]
    intro l h1 h2
    simp only [Snear, Sfar, Finset.mem_filter] at h1 h2
    omega
  rw [huniv, Finset.sum_union hdisj]
  have hnear : ∑ l ∈ Snear, ‖X k l‖ ≤ Real.sqrt (2 * (R : ℝ)) * β := by
    have hcs : (∑ l ∈ Snear, ‖X k l‖) ^ 2 ≤ (Snear.card : ℝ) * ∑ l ∈ Snear, ‖X k l‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Snear) (f := fun l => ‖X k l‖)
    have hcard : (Snear.card : ℝ) ≤ 2 * (R : ℝ) := by
      exact_mod_cast sum_dist_lt_card k R hR
    have hsq : ∑ l ∈ Snear, ‖X k l‖ ^ 2 ≤ β ^ 2 := by
      calc ∑ l ∈ Snear, ‖X k l‖ ^ 2
          ≤ ∑ l : Fin n, ‖X k l‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ ≤ ‖X‖ ^ 2 := sum_sq_row_le_opNorm_sq X k
        _ ≤ β ^ 2 := by nlinarith [norm_nonneg X]
    have hsq_le : (∑ l ∈ Snear, ‖X k l‖) ^ 2 ≤ (Real.sqrt (2 * (R : ℝ)) * β) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ l ∈ Snear, ‖X k l‖) ^ 2
          ≤ (Snear.card : ℝ) * ∑ l ∈ Snear, ‖X k l‖ ^ 2 := hcs
        _ ≤ (2 * (R : ℝ)) * β ^ 2 :=
            mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hnn1 : 0 ≤ ∑ l ∈ Snear, ‖X k l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (2 * (R : ℝ)) * β := mul_nonneg (Real.sqrt_nonneg _) hβ
    nlinarith
  have hfar : ∑ l ∈ Sfar, ‖X k l‖ ≤ M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
    have hJ' := hasJBound_iff_rpow.mp hJ
    calc ∑ l ∈ Sfar, ‖X k l‖
        ≤ ∑ l ∈ Sfar, M * (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) :=
          Finset.sum_le_sum fun l _ => hJ' k l
      _ = M * ∑ l ∈ Sfar, (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) := (Finset.mul_sum _ _ _).symm
      _ ≤ M * ((2 / (r - 1)) * (R : ℝ) ^ (-(r - 1))) :=
          mul_le_mul_of_nonneg_left (sum_far_rpow_le hr k R hR) hM
      _ = M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by ring
  exact add_le_add hnear hfar

lemma col_sum_le_split {r : ℝ} (hr : 1 < r) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {β M : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hOp : ‖X‖ ≤ β) (hJ : HasJBound r M X)
    (l : Fin n) (R : ℕ) (hR : 1 ≤ R) :
    ∑ k : Fin n, ‖X k l‖ ≤ Real.sqrt (2 * (R : ℝ)) * β + M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
  let Snear := Finset.univ.filter (fun k : Fin n => Nat.dist l.val k.val < R)
  let Sfar := Finset.univ.filter (fun k : Fin n => R ≤ Nat.dist l.val k.val)
  have huniv : (Finset.univ : Finset (Fin n)) = Snear ∪ Sfar := by
    ext k
    simp only [Snear, Sfar, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact lt_or_ge _ _
  have hdisj : Disjoint Snear Sfar := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Snear, Sfar, Finset.mem_filter] at h1 h2
    omega
  rw [huniv, Finset.sum_union hdisj]
  have hnear : ∑ k ∈ Snear, ‖X k l‖ ≤ Real.sqrt (2 * (R : ℝ)) * β := by
    have hcs : (∑ k ∈ Snear, ‖X k l‖) ^ 2 ≤ (Snear.card : ℝ) * ∑ k ∈ Snear, ‖X k l‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := Snear) (f := fun k => ‖X k l‖)
    have hcard : (Snear.card : ℝ) ≤ 2 * (R : ℝ) := by
      exact_mod_cast sum_dist_lt_card l R hR
    have hsq : ∑ k ∈ Snear, ‖X k l‖ ^ 2 ≤ β ^ 2 := by
      calc ∑ k ∈ Snear, ‖X k l‖ ^ 2
          ≤ ∑ k : Fin n, ‖X k l‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
        _ ≤ ‖X‖ ^ 2 := sum_sq_col_le_opNorm_sq X l
        _ ≤ β ^ 2 := by nlinarith [norm_nonneg X]
    have hsq_le : (∑ k ∈ Snear, ‖X k l‖) ^ 2 ≤ (Real.sqrt (2 * (R : ℝ)) * β) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      calc (∑ k ∈ Snear, ‖X k l‖) ^ 2
          ≤ (Snear.card : ℝ) * ∑ k ∈ Snear, ‖X k l‖ ^ 2 := hcs
        _ ≤ (2 * (R : ℝ)) * β ^ 2 :=
            mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    have hnn1 : 0 ≤ ∑ k ∈ Snear, ‖X k l‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hnn2 : 0 ≤ Real.sqrt (2 * (R : ℝ)) * β := mul_nonneg (Real.sqrt_nonneg _) hβ
    nlinarith
  have hfar : ∑ k ∈ Sfar, ‖X k l‖ ≤ M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by
    have hJ' := hasJBound_iff_rpow.mp hJ
    calc ∑ k ∈ Sfar, ‖X k l‖
        ≤ ∑ k ∈ Sfar, M * (1 + |((k : ℕ) : ℝ) - ((l : ℕ) : ℝ)|) ^ (-r) :=
          Finset.sum_le_sum fun k _ => hJ' k l
      _ = M * ∑ k ∈ Sfar, (1 + |((l : ℕ) : ℝ) - ((k : ℕ) : ℝ)|) ^ (-r) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by rw [abs_sub_comm]
      _ ≤ M * ((2 / (r - 1)) * (R : ℝ) ^ (-(r - 1))) :=
          mul_le_mul_of_nonneg_left (sum_far_rpow_le hr l R hR) hM
      _ = M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) := by ring
  exact add_le_add hnear hfar

def Ar (r : ℝ) : ℝ := Real.sqrt 2 + (2 : ℝ) ^ r / (r - 1)

lemma Ar_pos {r : ℝ} (hr : 1 < r) : 0 < Ar r := by
  unfold Ar
  have : 0 < r - 1 := by linarith
  positivity

lemma hasS1Bound_interp {r : ℝ} (hr : 1 < r) {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ)
    {β M : ℝ} (hβ : 0 < β) (hβM : β ≤ M) (hOp : ‖X‖ ≤ β) (hJ : HasJBound r M X) :
    HasS1Bound (Ar r * β ^ (1 - 1 / (2 * r - 1)) * M ^ (1 / (2 * r - 1))) X := by
  have hM : 0 < M := lt_of_lt_of_le hβ hβM
  have h2r : 0 < 2 * r - 1 := by linarith
  have hrm : 0 < r - 1 / 2 := by linarith
  let θ : ℝ := 1 / (2 * r - 1)
  let t : ℝ := (M / β) ^ (1 / (r - 1 / 2))
  have ht1 : 1 ≤ t := Real.one_le_rpow ((one_le_div hβ).mpr hβM) (by positivity)
  let R : ℕ := ⌊t⌋₊
  have hR1 : 1 ≤ R := Nat.le_floor (by exact_mod_cast ht1)
  have hRle : (R : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hRge : t / 2 ≤ (R : ℝ) := by
    have hlt : t < (R : ℝ) + 1 := Nat.lt_floor_add_one t
    have h1R : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR1
    linarith
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_half : t ^ ((1 : ℝ) / 2) * β = β ^ (1 - θ) * M ^ θ := by
    have he1 : (1 / (r - 1 / 2)) * ((1 : ℝ) / 2) = θ := by
      dsimp only [θ]
      have h2eq : r - 1 / 2 = (2 * r - 1) / 2 := by ring
      rw [h2eq]
      field_simp [h2r.ne']
    calc t ^ ((1 : ℝ) / 2) * β
        = (M / β) ^ ((1 / (r - 1 / 2)) * ((1 : ℝ) / 2)) * β := by
          rw [← Real.rpow_mul (div_nonneg hM.le hβ.le)]
      _ = (M / β) ^ θ * β := by rw [he1]
      _ = (M ^ θ / β ^ θ) * β := by rw [Real.div_rpow hM.le hβ.le]
      _ = (β ^ (1 : ℝ) / β ^ θ) * M ^ θ := by rw [Real.rpow_one]; ring
      _ = β ^ (1 - θ) * M ^ θ := by rw [← Real.rpow_sub hβ]
  have ht_far : M * t ^ (-(r - 1)) = β ^ (1 - θ) * M ^ θ := by
    have he2 : (1 / (r - 1 / 2)) * (-(r - 1)) = -(1 - θ) := by
      dsimp only [θ]
      have h2eq : r - 1 / 2 = (2 * r - 1) / 2 := by ring
      rw [h2eq]
      field_simp [h2r.ne']
      ring
    calc M * t ^ (-(r - 1))
        = M * (M / β) ^ ((1 / (r - 1 / 2)) * (-(r - 1))) := by
          rw [← Real.rpow_mul (div_nonneg hM.le hβ.le)]
      _ = M * (M / β) ^ (-(1 - θ)) := by rw [he2]
      _ = M * ((M / β) ^ (1 - θ))⁻¹ := by rw [Real.rpow_neg (div_nonneg hM.le hβ.le)]
      _ = M * (β ^ (1 - θ) / M ^ (1 - θ)) := by rw [Real.div_rpow hM.le hβ.le, inv_div]
      _ = β ^ (1 - θ) * (M ^ (1 : ℝ) / M ^ (1 - θ)) := by rw [Real.rpow_one]; ring
      _ = β ^ (1 - θ) * M ^ θ := by
          rw [← Real.rpow_sub hM]
          have : 1 - (1 - θ) = θ := by ring
          rw [this]
  have hsplit_bound : Real.sqrt (2 * (R : ℝ)) * β + M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) ≤
      Ar r * β ^ (1 - θ) * M ^ θ := by
    have hterm1 : Real.sqrt (2 * (R : ℝ)) * β ≤ Real.sqrt 2 * (β ^ (1 - θ) * M ^ θ) := by
      rw [Real.sqrt_mul (by norm_num), mul_assoc, ← ht_half]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
      refine mul_le_mul_of_nonneg_right ?_ hβ.le
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow hRpos.le hRle (by norm_num)
    have hterm2 : M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1)) ≤
        ((2 : ℝ) ^ r / (r - 1)) * (β ^ (1 - θ) * M ^ θ) := by
      have hRr : (R : ℝ) ^ (-(r - 1)) ≤ (t / 2) ^ (-(r - 1)) := by
        rw [Real.rpow_neg hRpos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
          (Real.rpow_le_rpow (by positivity) hRge (by linarith))
      have hdiv2 : (t / 2) ^ (-(r - 1)) = (2 : ℝ) ^ (r - 1) * t ^ (-(r - 1)) := by
        rw [Real.rpow_neg (by positivity), Real.div_rpow htpos.le (by norm_num), inv_div,
          Real.rpow_neg htpos.le, div_eq_mul_inv]
      have h2pow : (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ r := by
        calc (2 : ℝ) * (2 : ℝ) ^ (r - 1) = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (r - 1) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (1 + (r - 1)) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ r := by ring_nf
      have hcoef_nn : 0 ≤ M * (2 / (r - 1)) := mul_nonneg hM.le (div_nonneg (by norm_num) (by linarith))
      calc M * (2 / (r - 1)) * (R : ℝ) ^ (-(r - 1))
          ≤ M * (2 / (r - 1)) * ((2 : ℝ) ^ (r - 1) * t ^ (-(r - 1))) :=
            mul_le_mul_of_nonneg_left (hdiv2 ▸ hRr) hcoef_nn
        _ = ((2 * (2 : ℝ) ^ (r - 1)) / (r - 1)) * (M * t ^ (-(r - 1))) := by ring
        _ = ((2 : ℝ) ^ r / (r - 1)) * (β ^ (1 - θ) * M ^ θ) := by rw [h2pow, ht_far]
    unfold Ar
    linarith
  exact ⟨fun k => le_trans (row_sum_le_split hr X hβ.le hM.le hOp hJ k R hR1) hsplit_bound,
    fun l => le_trans (col_sum_le_split hr X hβ.le hM.le hOp hJ l R hR1) hsplit_bound⟩

lemma matrix_inv_of_opNorm_lt_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {b₁ : ℝ} (hb₁ : b₁ < 1) (hB : ‖(1 : Matrix (Fin n) (Fin n) ℂ) - A‖ ≤ b₁) :
    A⁻¹ * A = 1 := by
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_eq : ((1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVec v = v := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      change v - A.mulVecLin v = v
      rw [hv, sub_zero]
    have hnorm := Matrix.l2_opNorm_mulVec ((1 : Matrix (Fin n) (Fin n) ℂ) - A) (WithLp.toLp 2 v)
    change ‖WithLp.toLp 2 (((1 : Matrix (Fin n) (Fin n) ℂ) - A).mulVec v)‖ ≤
        ‖(1 : Matrix (Fin n) (Fin n) ℂ) - A‖ * ‖WithLp.toLp 2 v‖ at hnorm
    rw [hv_eq] at hnorm
    have hle : ‖WithLp.toLp 2 v‖ ≤ b₁ * ‖WithLp.toLp 2 v‖ :=
      le_trans hnorm (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have hzero : ‖WithLp.toLp 2 v‖ = 0 := by
      nlinarith [norm_nonneg (WithLp.toLp 2 v)]
    have hlp : WithLp.toLp 2 v = 0 := norm_eq_zero.mp hzero
    ext i
    exact congrArg (fun w : EuclideanSpace ℂ (Fin n) => w i) hlp
  have hsurj : Function.Surjective A.mulVecLin := LinearMap.injective_iff_surjective.mp hinj
  let e := LinearEquiv.ofBijective A.mulVecLin ⟨hinj, hsurj⟩
  let invM : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (e.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))
  have hmul : invM * A = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    have h1 : Matrix.toLin' invM = (e.symm : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :=
      Matrix.toLin'_toMatrix' _
    have h2 : Matrix.toLin' A = A.mulVecLin := rfl
    change (Matrix.toLin' invM) ((Matrix.toLin' A) v) = v
    rw [h1, h2]
    exact e.symm_apply_apply v
  have hdet : IsUnit A.det := by
    have hdm : invM.det * A.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 => by simp [h0] at hdm
  exact Matrix.nonsing_inv_mul A hdet

lemma neumann_remainder {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hinv : A⁻¹ * A = 1) (N : ℕ) :
    A⁻¹ = (∑ m ∈ Finset.range N, (1 - A) ^ m) + A⁻¹ * (1 - A) ^ N := by
  let B := (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have htel : A * ∑ m ∈ Finset.range N, B ^ m = 1 - B ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      have hAB : A * B ^ k = B ^ k - B * B ^ k := by
        have : A = 1 - B := by dsimp only [B]; abel
        rw [this, sub_mul, one_mul]
      rw [hAB]
      abel
  have hmul := congrArg (fun M => A⁻¹ * M) htel
  rw [← Matrix.mul_assoc, hinv, Matrix.one_mul, mul_sub, Matrix.mul_one] at hmul
  rw [hmul]
  abel

lemma opNorm_pow_le {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) {b₁ : ℝ}
    (hb₁ : 0 ≤ b₁) (hB : ‖B‖ ≤ b₁) :
    ∀ m : ℕ, 1 ≤ m → ‖B ^ m‖ ≤ b₁ ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => simpa using hB
  | succ k hk ih =>
    rw [pow_succ, pow_succ]
    calc ‖B ^ k * B‖ ≤ ‖B ^ k‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ b₁ ^ k * b₁ := mul_le_mul ih hB (norm_nonneg B) (pow_nonneg hb₁ k)

lemma hasJBound_sum {r : ℝ} {n : ℕ} {ι : Type*} (s : Finset ι)
    (F : ι → Matrix (Fin n) (Fin n) ℂ) (M : ι → ℝ)
    (hF : ∀ i ∈ s, HasJBound r (M i) (F i)) :
    HasJBound r (∑ i ∈ s, M i) (∑ i ∈ s, F i) := by
  intro k l
  simp only [Matrix.sum_apply]
  calc ‖∑ i ∈ s, F i k l‖ * jw r k l
      ≤ (∑ i ∈ s, ‖F i k l‖) * jw r k l :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) (jw_pos r k l).le
    _ = ∑ i ∈ s, ‖F i k l‖ * jw r k l := Finset.sum_mul _ _ _
    _ ≤ ∑ i ∈ s, M i := Finset.sum_le_sum fun i hi => hF i hi k l

lemma hasJBound_one {r : ℝ} (n : ℕ) : HasJBound r 1 (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro k l
  by_cases h : k = l
  · subst h; simp [jw_self]
  · simp [Matrix.one_apply_ne h]

lemma hasS1Bound_one (n : ℕ) : HasS1Bound 1 (1 : Matrix (Fin n) (Fin n) ℂ) := by
  constructor
  · intro k
    rw [Finset.sum_eq_single k]
    · simp
    · intro l _ hlk; simp [Matrix.one_apply_ne (Ne.symm hlk)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  · intro l
    rw [Finset.sum_eq_single l]
    · simp
    · intro k _ hkl; simp [Matrix.one_apply_ne hkl]
    · intro hl; exact absurd (Finset.mem_univ l) hl

end

end Mo282720Proof

theorem OMA.solution : type_of% @OMA.S_mo_282720.main := by
  intro r C b hr hC hb
  let b₁ : ℝ := max b (1 / 2)
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le (by norm_num) (le_max_right b (1 / 2))
  have hb₁_lt : b₁ < 1 := max_lt hb (by norm_num)
  have hb_le : b ≤ b₁ := le_max_left b (1 / 2)
  let θ : ℝ := 1 / (2 * r - 1)
  have h2r_pos : 0 < 2 * r - 1 := by linarith
  have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
  have hθ_lt : θ < 1 := by
    dsimp only [θ]
    rw [div_lt_one h2r_pos]
    linarith
  let α : ℝ := (1 + θ) / 2
  have hα_pos : 0 < α := by dsimp only [α]; linarith
  have hα_lt : α < 1 := by dsimp only [α]; linarith
  let A_r : ℝ := Mo282720Proof.Ar r
  have hAr_pos : 0 < A_r := Mo282720Proof.Ar_pos hr
  let K_J : ℝ := max 1 ((2 : ℝ) ^ (r + 1) * A_r)
  have hKJ_ge1 : 1 ≤ K_J := le_max_left _ _
  have hKJ_pos : 0 < K_J := lt_of_lt_of_le zero_lt_one hKJ_ge1
  have hKJ_ge : (2 : ℝ) ^ (r + 1) * A_r ≤ K_J := le_max_right _ _
  -- Scalar upper-bound sequence U_k for ||B^(2^k)||_J, independent of n and A.
  let U : ℕ → ℝ := Nat.rec (max (C + 1) 1)
    (fun k uk => K_J * (b₁ ^ (2 ^ k)) ^ (1 - θ) * uk ^ (1 + θ))
  have hU_ge : ∀ k : ℕ, b₁ ^ (2 ^ k) ≤ U k := by
    intro k
    induction k with
    | zero =>
      dsimp only [U]
      simpa using le_trans hb₁_lt.le (le_max_right (C + 1) 1)
    | succ k ih =>
      have hpos : 0 < b₁ ^ (2 ^ k) := pow_pos hb₁_pos _
      have hUpos : 0 < U k := lt_of_lt_of_le hpos ih
      change b₁ ^ (2 ^ (k + 1)) ≤ K_J * (b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ)
      have hpow_eq : b₁ ^ (2 ^ (k + 1)) = (b₁ ^ (2 ^ k)) ^ (1 - θ) * (b₁ ^ (2 ^ k)) ^ (1 + θ) := by
        rw [← Real.rpow_add hpos]
        have h2 : (1 - θ) + (1 + θ) = (2 : ℝ) := by ring
        rw [h2, Real.rpow_two, ← pow_mul, pow_succ]
      rw [hpow_eq]
      have h1 : (b₁ ^ (2 ^ k)) ^ (1 - θ) * (b₁ ^ (2 ^ k)) ^ (1 + θ) ≤
          (b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hpos.le ih (by linarith))
          (Real.rpow_pos_of_pos hpos _).le
      calc (b₁ ^ (2 ^ k)) ^ (1 - θ) * (b₁ ^ (2 ^ k)) ^ (1 + θ)
          ≤ 1 * ((b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ)) := by linarith
        _ ≤ K_J * ((b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ)) :=
            mul_le_mul_of_nonneg_right hKJ_ge1
              (mul_nonneg (Real.rpow_pos_of_pos hpos _).le (Real.rpow_pos_of_pos hUpos _).le)
        _ = K_J * (b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ) := by ring
  have hU_pos : ∀ k : ℕ, 0 < U k := fun k => lt_of_lt_of_le (pow_pos hb₁_pos _) (hU_ge k)
  -- Exact closed-form log-excess identity: D k = log(U k) / 2^k - log b1.
  let D : ℕ → ℝ := fun k => Real.log (U k) / ((2 : ℝ) ^ k) - Real.log b₁
  have hD_closed : ∀ k : ℕ, D k = α ^ k * D 0 + (Real.log K_J / θ) * (α ^ k - (1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero => simp [D]
    | succ k ih =>
      have hstep : D (k + 1) = α * D k + Real.log K_J / ((2 : ℝ) ^ (k + 1)) := by
        dsimp only [D]
        have hUsucc : U (k + 1) = K_J * (b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ) := rfl
        have hbpow_pos : 0 < b₁ ^ (2 ^ k) := pow_pos hb₁_pos _
        have hlog : Real.log (U (k + 1)) =
            Real.log K_J + (1 - θ) * ((2 : ℝ) ^ k * Real.log b₁) + (1 + θ) * Real.log (U k) := by
          rw [hUsucc, Real.log_mul (mul_ne_zero hKJ_pos.ne' (Real.rpow_pos_of_pos hbpow_pos _).ne')
              (Real.rpow_pos_of_pos (hU_pos k) _).ne',
            Real.log_mul hKJ_pos.ne' (Real.rpow_pos_of_pos hbpow_pos _).ne',
            Real.log_rpow hbpow_pos, Real.log_rpow (hU_pos k), Real.log_pow]
          push_cast; ring
        rw [hlog]
        have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
        dsimp only [α]
        rw [pow_succ]
        field_simp [h2ne]
        ring
      rw [hstep, ih]
      have h2ne : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      have h2pow : (1 / 2 : ℝ) ^ k = ((2 : ℝ) ^ k)⁻¹ := by rw [one_div, inv_pow]
      have h2pow1 : (1 / 2 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ (k + 1))⁻¹ := by rw [one_div, inv_pow]
      rw [pow_succ, h2pow, h2pow1, pow_succ]
      dsimp only [α]
      field_simp [hθ_pos.ne', h2ne]
      ring
  have hlogb_neg : Real.log b₁ < 0 := Real.log_neg hb₁_pos hb₁_lt
  -- Choose k0 independent of n and A so that A_r * U k0 <= 1 / (4 * 2^r).
  have hU_tendsto : Tendsto U atTop (nhds 0) := by
    have hD_tendsto : Tendsto D atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => α ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hα_pos.le hα_lt
      have h2 : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h3 : Tendsto (fun k : ℕ => α ^ k * D 0 + (Real.log K_J / θ) * (α ^ k - (1 / 2 : ℝ) ^ k))
          atTop (nhds (0 * D 0 + (Real.log K_J / θ) * (0 - 0))) :=
        (h1.mul_const (D 0)).add ((h1.sub h2).const_mul (Real.log K_J / θ))
      have hD_eq : D = fun k : ℕ => α ^ k * D 0 + (Real.log K_J / θ) * (α ^ k - (1 / 2 : ℝ) ^ k) :=
        funext hD_closed
      rw [hD_eq]
      simpa using h3
    have hD_ev : ∀ᶠ k in atTop, D k < (-Real.log b₁) / 2 :=
      hD_tendsto.eventually (gt_mem_nhds (by linarith))
    have hpow_zero : Tendsto (fun k : ℕ => (Real.sqrt b₁) ^ (2 ^ k)) atTop (nhds 0) := by
      have hsq_lt : Real.sqrt b₁ < 1 := by
        rw [Real.sqrt_lt' (by norm_num)]; simpa using hb₁_lt
      have hsub : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => le_trans hk (Nat.lt_two_pow_self.le)⟩
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg b₁) hsq_lt).comp hsub
    refine squeeze_zero' (Eventually.of_forall fun k => (hU_pos k).le) ?_ hpow_zero
    filter_upwards [hD_ev] with k hk
    have hlog_le : Real.log (U k) ≤ ((2 : ℝ) ^ k) * (Real.log b₁ / 2) := by
      dsimp only [D] at hk
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have h1 : Real.log (U k) / ((2 : ℝ) ^ k) ≤ Real.log b₁ / 2 := by linarith
      have h2 := (div_le_iff₀ h2pos).mp h1
      linarith
    have hexp_eq : Real.exp (((2 : ℝ) ^ k) * (Real.log b₁ / 2)) = (Real.sqrt b₁) ^ (2 ^ k) := by
      have hsq : Real.sqrt b₁ = Real.exp (Real.log b₁ / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hb₁_pos]; ring_nf
      rw [hsq, ← Real.exp_nat_mul]
      push_cast; ring_nf
    calc U k = Real.exp (Real.log (U k)) := (Real.exp_log (hU_pos k)).symm
      _ ≤ Real.exp (((2 : ℝ) ^ k) * (Real.log b₁ / 2)) := Real.exp_le_exp.mpr hlog_le
      _ = (Real.sqrt b₁) ^ (2 ^ k) := hexp_eq
  let eps_S : ℝ := 1 / (4 * (2 : ℝ) ^ r * A_r)
  have heps_pos : 0 < eps_S := by dsimp only [eps_S]; positivity
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hU_tendsto eps_S heps_pos)
  have hUk0_le : U k₀ ≤ eps_S := by
    have h := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos (hU_pos k₀)] at h
    exact h.le
  let m₀ : ℕ := 2 ^ k₀
  have hm0_pos : 1 ≤ m₀ := Nat.one_le_pow k₀ 2 (by norm_num)
  let M_Q : ℝ := U k₀
  have hMQ_pos : 0 < M_Q := hU_pos k₀
  let S_Q : ℝ := 1 / (4 * (2 : ℝ) ^ r)
  have hSQ_pos : 0 < S_Q := by dsimp only [S_Q]; positivity
  have hSQ_bound : A_r * M_Q ≤ S_Q := by
    calc A_r * M_Q ≤ A_r * eps_S := mul_le_mul_of_nonneg_left hUk0_le hAr_pos.le
      _ = S_Q := by dsimp only [eps_S, S_Q]; field_simp [hAr_pos.ne']
  -- Build fixed constants for the first m0 powers B^t (0 <= t < m0).
  let C₁ : ℝ := max (C + 1) 1
  have hC1_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let S₁ : ℝ := A_r * C₁
  have hS1_pos : 0 < S₁ := mul_pos hAr_pos hC1_pos
  let St : ℕ → ℝ := fun t => (max 1 S₁) ^ t
  let Mt : ℕ → ℝ := Nat.rec 1 (fun t mt => (2 : ℝ) ^ r * (mt * S₁ + St t * C₁))
  have hSt_pos : ∀ t, 0 < St t := fun t => pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 S₁)) t
  have hMt_pos : ∀ t, 0 < Mt t := by
    intro t
    induction t with
    | zero => exact zero_lt_one
    | succ t ih =>
      change 0 < (2 : ℝ) ^ r * (Mt t * S₁ + St t * C₁)
      have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
      have := hSt_pos t
      positivity
  let C_block : ℝ := ∑ t ∈ Finset.range m₀, (Mt t + (2 : ℝ) ^ r * (2 * M_Q * St t + 2 * S_Q * Mt t))
  have hCblock_pos : 0 < C_block := by
    have h0mem : 0 ∈ Finset.range m₀ := Finset.mem_range.mpr (by omega)
    have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
    have h0pos : 0 < Mt 0 + (2 : ℝ) ^ r * (2 * M_Q * St 0 + 2 * S_Q * Mt 0) := by
      have := hMt_pos 0; have := hSt_pos 0; positivity
    exact lt_of_lt_of_le h0pos
      (Finset.single_le_sum (f := fun t => Mt t + (2 : ℝ) ^ r * (2 * M_Q * St t + 2 * S_Q * Mt t))
        (fun t _ => by have := hMt_pos t; have := hSt_pos t; positivity) h0mem)
  refine ⟨C_block, hCblock_pos, ?_⟩
  intro n A hA_decay hB_op
  let B : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ) - A
  have hB_op1 : ‖B‖ ≤ b₁ := le_trans hB_op hb_le
  have hBJ : Mo282720Proof.HasJBound r C₁ B := by
    intro k l
    have hA_kl : ‖A k l‖ * Mo282720Proof.jw r k l ≤ C :=
      (Mo282720Proof.hasJBound_iff_rpow.mpr hA_decay) k l
    have h1_kl : ‖(1 : Matrix (Fin n) (Fin n) ℂ) k l‖ * Mo282720Proof.jw r k l ≤ 1 :=
      Mo282720Proof.hasJBound_one n k l
    calc ‖B k l‖ * Mo282720Proof.jw r k l
        = ‖(1 : Matrix (Fin n) (Fin n) ℂ) k l - A k l‖ * Mo282720Proof.jw r k l := rfl
      _ ≤ (‖(1 : Matrix (Fin n) (Fin n) ℂ) k l‖ + ‖A k l‖) * Mo282720Proof.jw r k l :=
          mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Mo282720Proof.jw_pos r k l).le
      _ = ‖(1 : Matrix (Fin n) (Fin n) ℂ) k l‖ * Mo282720Proof.jw r k l +
            ‖A k l‖ * Mo282720Proof.jw r k l := add_mul _ _ _
      _ ≤ 1 + C := add_le_add h1_kl hA_kl
      _ ≤ C₁ := by dsimp only [C₁]; linarith [le_max_left (C + 1) 1]
  have hBS1 : Mo282720Proof.HasS1Bound S₁ B := by
    have h1 := Mo282720Proof.hasS1Bound_interp hr B hb₁_pos
      (le_trans hb₁_lt.le (le_max_right (C + 1) 1)) hB_op1 hBJ
    have hle : A_r * b₁ ^ (1 - θ) * C₁ ^ θ ≤ S₁ := by
      have hb_le_C1 : b₁ ≤ C₁ := le_trans hb₁_lt.le (le_max_right (C + 1) 1)
      calc A_r * b₁ ^ (1 - θ) * C₁ ^ θ
          ≤ A_r * C₁ ^ (1 - θ) * C₁ ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hC1_pos _).le
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow hb₁_pos.le hb_le_C1 (by linarith)) hAr_pos.le
        _ = A_r * (C₁ ^ (1 - θ) * C₁ ^ θ) := by ring
        _ = A_r * C₁ := by
            rw [← Real.rpow_add hC1_pos]
            have : 1 - θ + θ = 1 := by ring
            rw [this, Real.rpow_one]
    exact ⟨fun k => le_trans (h1.1 k) hle, fun l => le_trans (h1.2 l) hle⟩
  -- Prove HasJBound r (U k) (B^(2^k)) for all k by induction.
  have hBkJ : ∀ k : ℕ, Mo282720Proof.HasJBound r (U k) (B ^ (2 ^ k)) := by
    intro k
    induction k with
    | zero => simpa [U, C₁] using hBJ
    | succ k ih =>
      have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      have hop : ‖B ^ (2 ^ k)‖ ≤ b₁ ^ (2 ^ k) :=
        Mo282720Proof.opNorm_pow_le B hb₁_pos.le hB_op1 (2 ^ k) h2k_ge1
      have hS := Mo282720Proof.hasS1Bound_interp hr (B ^ (2 ^ k))
        (pow_pos hb₁_pos _) (hU_ge k) hop ih
      have hmul := Mo282720Proof.hasJBound_mul (by linarith) (hU_pos k).le (hU_pos k).le ih hS ih hS
      have hpow_eq : B ^ (2 ^ (k + 1)) = B ^ (2 ^ k) * B ^ (2 ^ k) := by
        rw [pow_succ, mul_two, pow_add]
      rw [hpow_eq]
      intro i j
      have hle := hmul i j
      have h2pow : (2 : ℝ) ^ r * (2 : ℝ) = (2 : ℝ) ^ (r + 1) := by
        calc (2 : ℝ) ^ r * (2 : ℝ) = (2 : ℝ) ^ r * (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = (2 : ℝ) ^ (r + 1) := (Real.rpow_add (by norm_num) r 1).symm
      have hconst : (2 : ℝ) ^ r *
          (U k * (A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ) +
            A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ * U k) ≤ U (k + 1) := by
        change (2 : ℝ) ^ r *
            (U k * (A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ) +
              A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ * U k) ≤
            K_J * (b₁ ^ (2 ^ k)) ^ (1 - θ) * (U k) ^ (1 + θ)
        have hUexp : U k * (U k) ^ θ = (U k) ^ (1 + θ) := by
          calc U k * (U k) ^ θ = (U k) ^ (1 : ℝ) * (U k) ^ θ := by rw [Real.rpow_one]
            _ = (U k) ^ (1 + θ) := (Real.rpow_add (hU_pos k) 1 θ).symm
        calc (2 : ℝ) ^ r *
              (U k * (A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ) +
                A_r * (b₁ ^ 2 ^ k) ^ (1 - θ) * U k ^ θ * U k)
            = ((2 : ℝ) ^ r * 2 * A_r) * (b₁ ^ 2 ^ k) ^ (1 - θ) * (U k * (U k) ^ θ) := by ring
          _ = ((2 : ℝ) ^ (r + 1) * A_r) * (b₁ ^ 2 ^ k) ^ (1 - θ) * (U k) ^ (1 + θ) := by
              rw [h2pow, hUexp]
          _ ≤ K_J * (b₁ ^ 2 ^ k) ^ (1 - θ) * (U k) ^ (1 + θ) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos (hU_pos k) _).le
              exact mul_le_mul_of_nonneg_right hKJ_ge
                (Real.rpow_pos_of_pos (pow_pos hb₁_pos _) _).le
      exact le_trans hle hconst
  -- Set Q = B^m0 and establish geometric decay of ||Q^j||_1 and ||Q^j||_J.
  let Q : Matrix (Fin n) (Fin n) ℂ := B ^ m₀
  have hQJ : Mo282720Proof.HasJBound r M_Q Q := hBkJ k₀
  have hQS1 : Mo282720Proof.HasS1Bound S_Q Q := by
    have hop : ‖Q‖ ≤ b₁ ^ m₀ := Mo282720Proof.opNorm_pow_le B hb₁_pos.le hB_op1 m₀ hm0_pos
    have h1 := Mo282720Proof.hasS1Bound_interp hr Q (pow_pos hb₁_pos _) (hU_ge k₀) hop hQJ
    have hle : A_r * (b₁ ^ m₀) ^ (1 - θ) * M_Q ^ θ ≤ S_Q := by
      calc A_r * (b₁ ^ m₀) ^ (1 - θ) * M_Q ^ θ
          ≤ A_r * M_Q ^ (1 - θ) * M_Q ^ θ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hMQ_pos _).le
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (pow_pos hb₁_pos _).le (hU_ge k₀) (by linarith)) hAr_pos.le
        _ = A_r * (M_Q ^ (1 - θ) * M_Q ^ θ) := by ring
        _ = A_r * M_Q := by
            rw [← Real.rpow_add hMQ_pos]
            have : 1 - θ + θ = 1 := by ring
            rw [this, Real.rpow_one]
        _ ≤ S_Q := hSQ_bound
    exact ⟨fun k => le_trans (h1.1 k) hle, fun l => le_trans (h1.2 l) hle⟩
  have hSQ_le_half : S_Q ≤ 1 / 2 := by
    dsimp only [S_Q]
    have h2r_ge : (1 : ℝ) ≤ (2 : ℝ) ^ r := Real.one_le_rpow (by norm_num) (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hQjS1 : ∀ j : ℕ, 1 ≤ j → Mo282720Proof.HasS1Bound (S_Q * (1 / 2 : ℝ) ^ (j - 1)) (Q ^ j) := by
    intro j hj
    have h1 := Mo282720Proof.hasS1Bound_pow hSQ_pos.le hQS1 j hj
    have hle : S_Q ^ j ≤ S_Q * (1 / 2 : ℝ) ^ (j - 1) := by
      have hj_eq : j = (j - 1) + 1 := by omega
      conv_lhs => rw [hj_eq, pow_succ']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hSQ_pos.le hSQ_le_half _) hSQ_pos.le
    exact ⟨fun k => le_trans (h1.1 k) hle, fun l => le_trans (h1.2 l) hle⟩
  have hQjJ : ∀ j : ℕ, 1 ≤ j → Mo282720Proof.HasJBound r (M_Q * (1 / 2 : ℝ) ^ (j - 1)) (Q ^ j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simpa using hQJ
    | succ j hj ih =>
      have hSj := hQjS1 j hj
      have hmul := Mo282720Proof.hasJBound_mul (by linarith)
        (mul_nonneg hMQ_pos.le (by positivity)) hMQ_pos.le ih hSj hQJ hQS1
      rw [pow_succ]
      intro k l
      have hstep := hmul k l
      have h2rS : (2 : ℝ) ^ r * S_Q = 1 / 4 := by
        dsimp only [S_Q]; field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) r).ne']
      have hbound : (2 : ℝ) ^ r * (M_Q * (1 / 2 : ℝ) ^ (j - 1) * S_Q + S_Q * (1 / 2 : ℝ) ^ (j - 1) * M_Q) =
          M_Q * (1 / 2 : ℝ) ^ j := by
        have hj_eq : (1 / 2 : ℝ) ^ j = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1) := by
          have : j = (j - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ']
        rw [hj_eq]
        calc (2 : ℝ) ^ r * (M_Q * (1 / 2 : ℝ) ^ (j - 1) * S_Q + S_Q * (1 / 2 : ℝ) ^ (j - 1) * M_Q)
            = 2 * ((2 : ℝ) ^ r * S_Q) * (M_Q * (1 / 2 : ℝ) ^ (j - 1)) := by ring
          _ = 2 * (1 / 4) * (M_Q * (1 / 2 : ℝ) ^ (j - 1)) := by rw [h2rS]
          _ = M_Q * ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (j - 1)) := by ring
      rw [Nat.add_sub_cancel, ← hbound]
      exact hstep
  -- Bounds for B^t for all t : N.
  have hBtS : ∀ t : ℕ, Mo282720Proof.HasS1Bound (St t) (B ^ t) := by
    intro t
    induction t with
    | zero =>
      simpa [St] using Mo282720Proof.hasS1Bound_one n
    | succ t ih =>
      rw [pow_succ]
      have hmul := Mo282720Proof.hasS1Bound_mul (hSt_pos t).le ih hBS1
      have hle : St t * S₁ ≤ St (t + 1) := by
        dsimp only [St]
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (le_max_right 1 S₁) (hSt_pos t).le
      exact ⟨fun k => le_trans (hmul.1 k) hle, fun l => le_trans (hmul.2 l) hle⟩
  have hBtJ : ∀ t : ℕ, Mo282720Proof.HasJBound r (Mt t) (B ^ t) := by
    intro t
    induction t with
    | zero =>
      simpa [Mt] using Mo282720Proof.hasJBound_one (r := r) n
    | succ t ih =>
      rw [pow_succ]
      exact Mo282720Proof.hasJBound_mul (by linarith) (hMt_pos t).le hC1_pos.le
        ih (hBtS t) hBJ hBS1
  -- Uniform bound on finite partial sums sum_{m < L * m0} B^m.
  have hpartial : ∀ L : ℕ, Mo282720Proof.HasJBound r C_block
      (∑ m ∈ Finset.range (L * m₀), B ^ m) := by
    intro L
    have hsplit_sum : ∑ m ∈ Finset.range (L * m₀), B ^ m =
        ∑ t ∈ Finset.range m₀, ∑ j ∈ Finset.range L, Q ^ j * B ^ t := by
      rw [Finset.sum_comm]
      induction L with
      | zero => simp
      | succ L ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        dsimp only [Q]
        rw [← pow_mul, ← pow_add, mul_comm L m₀]
    rw [hsplit_sum]
    refine Mo282720Proof.hasJBound_sum (Finset.range m₀) _ _ fun t _ => ?_
    cases L with
    | zero =>
      intro k l
      have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
      have := hMt_pos t; have := hSt_pos t
      simp only [Finset.range_zero, Finset.sum_empty, Matrix.zero_apply, norm_zero, zero_mul]
      positivity
    | succ L' =>
      rw [Finset.sum_range_succ']
      have h0 : Mo282720Proof.HasJBound r (Mt t) (Q ^ 0 * B ^ t) := by
        simpa using hBtJ t
      have hrest : Mo282720Proof.HasJBound r
          (∑ j ∈ Finset.range L', (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * (1 / 2 : ℝ) ^ j)
          (∑ j ∈ Finset.range L', Q ^ (j + 1) * B ^ t) := by
        refine Mo282720Proof.hasJBound_sum (Finset.range L') _ _ fun j _ => ?_
        have hj1 : 1 ≤ j + 1 := Nat.succ_le_succ (Nat.zero_le j)
        have hmul := Mo282720Proof.hasJBound_mul (by linarith)
          (mul_nonneg hMQ_pos.le (by positivity)) (hMt_pos t).le
          (hQjJ (j + 1) hj1) (hQjS1 (j + 1) hj1) (hBtJ t) (hBtS t)
        intro k l
        have hstep := hmul k l
        rw [Nat.add_sub_cancel] at hstep
        have heq : (2 : ℝ) ^ r * (M_Q * (1 / 2 : ℝ) ^ j * St t + S_Q * (1 / 2 : ℝ) ^ j * Mt t) =
            (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * (1 / 2 : ℝ) ^ j := by ring
        rwa [heq] at hstep
      intro k l
      have hsum_le : ‖(∑ j ∈ Finset.range L', Q ^ (j + 1) * B ^ t + Q ^ 0 * B ^ t) k l‖ *
            Mo282720Proof.jw r k l ≤
          (∑ j ∈ Finset.range L', (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * (1 / 2 : ℝ) ^ j) + Mt t := by
        rw [Matrix.add_apply]
        calc ‖(∑ j ∈ Finset.range L', Q ^ (j + 1) * B ^ t) k l + (Q ^ 0 * B ^ t) k l‖ *
              Mo282720Proof.jw r k l
            ≤ (‖(∑ j ∈ Finset.range L', Q ^ (j + 1) * B ^ t) k l‖ + ‖(Q ^ 0 * B ^ t) k l‖) *
                Mo282720Proof.jw r k l :=
              mul_le_mul_of_nonneg_right (norm_add_le _ _) (Mo282720Proof.jw_pos r k l).le
          _ = ‖(∑ j ∈ Finset.range L', Q ^ (j + 1) * B ^ t) k l‖ * Mo282720Proof.jw r k l +
                ‖(Q ^ 0 * B ^ t) k l‖ * Mo282720Proof.jw r k l := add_mul _ _ _
          _ ≤ (∑ j ∈ Finset.range L', (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * (1 / 2 : ℝ) ^ j) + Mt t :=
              add_le_add (hrest k l) (h0 k l)
      have hgeom' : ∑ j ∈ Finset.range L', (1 / 2 : ℝ) ^ j ≤ 2 := by
        have h1 := geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1) L'
        have h2 : ((1 / 2 : ℝ) ^ L' - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ L' := by ring
        have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ L' := by positivity
        rw [h1, h2]
        linarith
      have hbound_rest : ∑ j ∈ Finset.range L',
          (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * (1 / 2 : ℝ) ^ j ≤
          (2 : ℝ) ^ r * (2 * M_Q * St t + 2 * S_Q * Mt t) := by
        rw [← Finset.mul_sum]
        have h2r : 0 < (2 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) r
        have hnn : 0 ≤ (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) := by
          have := hSt_pos t; have := hMt_pos t; positivity
        calc (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * ∑ j ∈ Finset.range L', (1 / 2 : ℝ) ^ j
            ≤ (2 : ℝ) ^ r * (M_Q * St t + S_Q * Mt t) * 2 :=
              mul_le_mul_of_nonneg_left hgeom' hnn
          _ = (2 : ℝ) ^ r * (2 * M_Q * St t + 2 * S_Q * Mt t) := by ring
      linarith
  -- Conclude via Neumann remainder as L -> infty.
  have hinv : A⁻¹ * A = 1 := Mo282720Proof.matrix_inv_of_opNorm_lt_one hb₁_lt hB_op1
  rw [← Mo282720Proof.hasJBound_iff_rpow]
  intro k l
  have happrox : ∀ L : ℕ, 1 ≤ L →
      ‖A⁻¹ k l‖ * Mo282720Proof.jw r k l ≤
        C_block + ‖A⁻¹‖ * b₁ ^ (L * m₀) * Mo282720Proof.jw r k l := by
    intro L hL
    have hrem := Mo282720Proof.neumann_remainder A hinv (L * m₀)
    have hLm0 : 1 ≤ L * m₀ := Nat.mul_le_mul hL hm0_pos
    have hrem_kl : ‖(A⁻¹ * B ^ (L * m₀)) k l‖ ≤ ‖A⁻¹‖ * b₁ ^ (L * m₀) := by
      calc ‖(A⁻¹ * B ^ (L * m₀)) k l‖
          ≤ ‖A⁻¹ * B ^ (L * m₀)‖ := Mo282720Proof.entry_norm_le_opNorm _ k l
        _ ≤ ‖A⁻¹‖ * ‖B ^ (L * m₀)‖ := norm_mul_le _ _
        _ ≤ ‖A⁻¹‖ * b₁ ^ (L * m₀) :=
            mul_le_mul_of_nonneg_left
              (Mo282720Proof.opNorm_pow_le B hb₁_pos.le hB_op1 (L * m₀) hLm0) (norm_nonneg _)
    calc ‖A⁻¹ k l‖ * Mo282720Proof.jw r k l
        = ‖((∑ m ∈ Finset.range (L * m₀), B ^ m) + A⁻¹ * B ^ (L * m₀)) k l‖ *
            Mo282720Proof.jw r k l := by rw [← hrem]
      _ ≤ (‖(∑ m ∈ Finset.range (L * m₀), B ^ m) k l‖ + ‖(A⁻¹ * B ^ (L * m₀)) k l‖) *
            Mo282720Proof.jw r k l :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (Mo282720Proof.jw_pos r k l).le
      _ = ‖(∑ m ∈ Finset.range (L * m₀), B ^ m) k l‖ * Mo282720Proof.jw r k l +
            ‖(A⁻¹ * B ^ (L * m₀)) k l‖ * Mo282720Proof.jw r k l := add_mul _ _ _
      _ ≤ C_block + ‖A⁻¹‖ * b₁ ^ (L * m₀) * Mo282720Proof.jw r k l :=
          add_le_add (hpartial L k l)
            (mul_le_mul_of_nonneg_right hrem_kl (Mo282720Proof.jw_pos r k l).le)
  have htend : Tendsto (fun L : ℕ => C_block + ‖A⁻¹‖ * b₁ ^ (L * m₀) * Mo282720Proof.jw r k l)
      atTop (nhds C_block) := by
    have hpow : Tendsto (fun L : ℕ => (b₁ ^ m₀) ^ L) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hb₁_pos.le m₀)
        (pow_lt_one₀ hb₁_pos.le hb₁_lt (by omega))
    have hpow' : (fun L : ℕ => C_block + ‖A⁻¹‖ * b₁ ^ (L * m₀) * Mo282720Proof.jw r k l) =
        fun L => C_block + ‖A⁻¹‖ * (b₁ ^ m₀) ^ L * Mo282720Proof.jw r k l := by
      ext L; rw [mul_comm L m₀, pow_mul]
    rw [hpow']
    have h1 := ((hpow.const_mul ‖A⁻¹‖).mul_const (Mo282720Proof.jw r k l)).const_add C_block
    simpa using h1
  exact ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, happrox⟩)
