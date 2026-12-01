import OMAStatements.S_mo_448538

-- Disproof: the cubics p = eps x - A x^2 + B x^3 (A = 1/(M+2), eps = A^2, B = 1 + A - eps) map
-- [0,1] to itself, are inside (0,1) on (0,1), and have Bernstein coefficient b_2 < 0 at every
-- degree n <= M, so no bound depending only on the degree exists.

namespace OMA.Q448538
open Polynomial Finset OMA.S_mo_448538


lemma oneSubX (m : ℕ) : ((1 - X : ℝ[X]) ^ m).coeff 0 = 1 ∧ ((1 - X : ℝ[X]) ^ m).coeff 1 = -(m : ℝ) ∧
    ((1 - X : ℝ[X]) ^ m).coeff 2 = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp [coeff_one]
  | succ m ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    have e : ∀ j, ((1 - X : ℝ[X]) ^ (m + 1)).coeff j =
        ((1 - X : ℝ[X]) ^ m).coeff j - ((1 - X : ℝ[X]) ^ m * X).coeff j := by
      intro j; rw [pow_succ, mul_sub, mul_one, coeff_sub]
    refine ⟨?_, ?_, ?_⟩
    · rw [e, coeff_mul_X_zero, h0]; ring
    · rw [e, show (1 : ℕ) = 0 + 1 from rfl, coeff_mul_X, h0]
      simp only [zero_add] at h1 ⊢
      rw [h1]; push_cast; ring
    · rw [e, show (2 : ℕ) = 1 + 1 from rfl, coeff_mul_X, h1]
      rw [show (1 + 1 : ℕ) = 2 from rfl, h2]; push_cast; ring

lemma bern_coeff (n k j : ℕ) : (bernsteinPolynomial ℝ n k).coeff j =
    if k ≤ j then (n.choose k : ℝ) * ((1 - X : ℝ[X]) ^ (n - k)).coeff (j - k) else 0 := by
  rw [bernsteinPolynomial, ← C_eq_natCast, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  split_ifs <;> simp

lemma bern_deg (n k j : ℕ) (hj : n < j) : (bernsteinPolynomial ℝ n k).coeff j = 0 := by
  apply coeff_eq_zero_of_natDegree_lt
  refine lt_of_le_of_lt ?_ hj
  have h2 : (X ^ k : ℝ[X]).natDegree ≤ k := natDegree_X_pow_le k
  have h3 : ((1 - X : ℝ[X]) ^ (n - k)).natDegree ≤ n - k := by
    have h4 : (1 - X : ℝ[X]).natDegree ≤ 1 := (natDegree_sub_le _ _).trans (by simp)
    exact (natDegree_pow_le_of_le (n - k) h4).trans (by simp)
  rcases le_or_gt k n with h | h
  · rw [bernsteinPolynomial]
    have h1 : ((n.choose k : ℕ) : ℝ[X]).natDegree ≤ 0 := (natDegree_natCast _).le
    have := natDegree_mul_le_of_le (natDegree_mul_le_of_le h1 h2) h3
    omega
  · rw [bernsteinPolynomial, Nat.choose_eq_zero_of_lt h]
    simp
lemma sum_coeff (n j : ℕ) (b : ℕ → ℝ) :
    (∑ k ∈ range (n + 1), C (b k) * bernsteinPolynomial ℝ n k).coeff j =
      ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial ℝ n k).coeff j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul]

lemma low_sum (n j : ℕ) (hn : 2 ≤ n) (hj : j ≤ 2) (b : ℕ → ℝ) :
    ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial ℝ n k).coeff j =
      b 0 * (bernsteinPolynomial ℝ n 0).coeff j + b 1 * (bernsteinPolynomial ℝ n 1).coeff j +
        b 2 * (bernsteinPolynomial ℝ n 2).coeff j := by
  rw [show n + 1 = 3 + (n - 2) by omega, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := range (n - 2)) (fun x _ => by
    rw [bern_coeff, if_neg (by omega)]; ring)]
  simp [Finset.sum_range_succ]

lemma family (N : ℕ) : ∃ p : Polynomial ℝ,
    p.natDegree = 3 ∧ p.eval 0 = 0 ∧ p.eval 1 = 1 ∧
    (∀ x ∈ Set.Ioo (0:ℝ) 1, p.eval x ∈ Set.Ioo (0:ℝ) 1) ∧
    (∀ n ≤ N, ∀ b : ℕ → ℝ, (∀ k ≤ n, b k ∈ Set.Icc (0 : ℝ) 1) →
      p ≠ ∑ k ∈ range (n + 1), C (b k) * bernsteinPolynomial ℝ n k) := by
  set M : ℝ := (N : ℝ) + 2 with hMdef
  have hM : 2 ≤ M := by have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  set A : ℝ := 1 / M with hA
  have hA0 : 0 < A := by positivity
  have hA1 : A ≤ 1 / 2 := by rw [hA, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  set ε : ℝ := A ^ 2 with hε
  set B : ℝ := 1 + A - ε with hB
  have hB1 : 1 ≤ B := by nlinarith
  refine ⟨C B * X ^ 3 + C (-A) * X ^ 2 + C ε * X + C 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact natDegree_cubic (by linarith)
  · simp
  · simp [hB]; ring
  · intro x hx
    obtain ⟨hx0, hx1⟩ := hx
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, Set.mem_Ioo]
    constructor
    · have h1 : 0 < B * x ^ 2 - A * x + ε := by nlinarith [sq_nonneg (x - A / 2)]
      nlinarith
    · have h2 : 0 < 1 + x + x ^ 2 + A * x ^ 2 - ε * x * (1 + x) := by nlinarith
      have h3 : 0 < (1 - x) * (1 + x + x ^ 2 + A * x ^ 2 - ε * x * (1 + x)) := by
        apply mul_pos <;> linarith
      nlinarith
  · intro n hn b hb hp
    have hc : ∀ j, (C B * X ^ 3 + C (-A) * X ^ 2 + C ε * X + C 0 : ℝ[X]).coeff j =
        ∑ k ∈ range (n + 1), b k * (bernsteinPolynomial ℝ n k).coeff j := by
      intro j; rw [hp, sum_coeff]
    rcases lt_or_ge n 3 with h3 | h3
    · have := hc 3
      rw [Finset.sum_eq_zero (fun k _ => by rw [bern_deg n k 3 h3]; ring)] at this
      simp [coeff_X, coeff_C, coeff_X_pow] at this
      linarith
    · have c0 := hc 0
      have c1 := hc 1
      have c2 := hc 2
      rw [low_sum n 0 (by omega) (by norm_num)] at c0
      rw [low_sum n 1 (by omega) (by norm_num)] at c1
      rw [low_sum n 2 (by omega) (by norm_num)] at c2
      simp only [bern_coeff] at c0 c1 c2
      obtain ⟨o0, o1, o2⟩ := oneSubX n
      obtain ⟨p0, p1, -⟩ := oneSubX (n - 1)
      simp [coeff_X, coeff_C, coeff_X_pow, o0, o1, o2, p0, p1, Nat.cast_choose_two] at c0 c1 c2
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hn1] at c2
      have hb2 := (hb 2 (by omega)).1
      have hnR : (3 : ℝ) ≤ n := by exact_mod_cast h3
      have hnN : (n : ℝ) ≤ N := by exact_mod_cast hn
      have e0 : b 0 = 0 := c0.symm
      have q := (oneSubX (n - 2)).1
      rw [q, e0] at c2
      rw [e0] at c1
      have e1 : b 1 * n = ε := by linarith
      have key : b 2 * (n * (n - 1) / 2) = (n - 1) * ε - A := by
        have : b 1 * (n * (n - 1)) = ε * (n - 1) := by rw [← e1]; ring
        linarith
      have hAM : A * M = 1 := by rw [hA]; field_simp
      have hlt : ((n : ℝ) - 1) * A < 1 := by nlinarith
      have hneg : (n - 1) * ε - A < 0 := by rw [hε]; nlinarith
      have hpos : 0 ≤ b 2 * (n * (n - 1) / 2) := by
        apply mul_nonneg hb2; nlinarith
      linarith

end OMA.Q448538

open OMA.S_mo_448538 OMA.Q448538 Polynomial Finset in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_448538.main) := by
  rintro ⟨Bd, hBd⟩
  obtain ⟨p, hdeg, h0, h1, hint, hno⟩ := family (Bd 3)
  have hcl : ∀ x ∈ Set.Icc (0 : ℝ) 1, p.eval x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · rw [← h, h0]; exact ⟨le_refl _, zero_le_one⟩
    rcases eq_or_lt_of_le hx.2 with h' | h'
    · rw [h', h1]; exact ⟨zero_le_one, le_refl _⟩
    exact Set.Ioo_subset_Icc_self (hint x ⟨h, h'⟩)
  obtain ⟨n, hn, b, hb, hp⟩ := hBd p hcl hint
  rw [hdeg] at hn
  apply hno n hn (fun k => if h : k < n + 1 then b ⟨k, h⟩ else 0)
  · intro k hk
    rw [dif_pos (by omega)]
    exact hb _
  · rw [hp, ← Fin.sum_univ_eq_sum_range (fun k => C (if h : k < n + 1 then b ⟨k, h⟩ else 0) *
      bernsteinPolynomial ℝ n k)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dif_pos k.2, bernsteinPolynomial, C_mul, ← C_eq_natCast]
    ring
