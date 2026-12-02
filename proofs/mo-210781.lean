import OMAStatements.S_mo_210781
import Mathlib

-- Proof against the statement in pull request 123018.

namespace OMA.S_mo_210781.W
open OMA.S_mo_210781

theorem proj (x y a b : ℝ) (hs : 0 < a ^ 2 + b ^ 2) :
    ((x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 + ((x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * a + y * b) ^ 2 / (a ^ 2 + b ^ 2) ∧
    (x - (x * a + y * b) / (a ^ 2 + b ^ 2) * a) ^ 2 + (y - (x * a + y * b) / (a ^ 2 + b ^ 2) * b) ^ 2
        = (x * b - y * a) ^ 2 / (a ^ 2 + b ^ 2) := by
  constructor
  · field_simp
  · field_simp; ring

/-- a witness point (x, y) with x = p - 2, y = q - 2 -/
theorem witness (a b R ε : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ 2 ∨ q ≠ 2)
    (hR : ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 ≤ R ^ 2)
    (hx : 0 ≤ (p : ℝ) - 2) (hy : 0 ≤ (q : ℝ) - 2)
    (hd : (((p : ℝ) - 2) * b - ((q : ℝ) - 2) * a) ^ 2 ≤ ε ^ 2 * (a ^ 2 + b ^ 2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (p ≠ 2 ∨ q ≠ 2) ∧
      ((p : ℝ) - 2)^2 + ((q : ℝ) - 2)^2 ≤ R^2 ∧
      ∃ t : ℝ, 0 ≤ t ∧ (t*a)^2 + (t*b)^2 ≤ R^2 ∧
        (((p : ℝ) - 2) - t*a)^2 + (((q : ℝ) - 2) - t*b)^2 ≤ ε^2 := by
  have hs : 0 < a ^ 2 + b ^ 2 := by
    rcases lt_or_eq_of_le ha with h | h
    · positivity
    · subst h; simp at hab; positivity
  set x := (p : ℝ) - 2
  set y := (q : ℝ) - 2
  obtain ⟨e1, e2⟩ := proj x y a b hs
  refine ⟨p, q, hp, hq, hpq, hR, (x * a + y * b) / (a ^ 2 + b ^ 2), by positivity, ?_, ?_⟩
  · rw [e1, div_le_iff₀ hs]
    nlinarith [sq_nonneg (x * b - y * a)]
  · rw [e2, div_le_iff₀ hs]; linarith

theorem pt_ge (p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    0 ≤ (p : ℝ) - 2 ∧ 0 ≤ (q : ℝ) - 2 := by
  have := hp.two_le; have := hq.two_le
  constructor
  · have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    linarith
  · have : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
    linarith

theorem pt_norm (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ 2 ∨ q ≠ 2) :
    1 ≤ ((p : ℝ) - 2) ^ 2 + ((q : ℝ) - 2) ^ 2 := by
  have h2p := hp.two_le
  have h2q := hq.two_le
  rcases hpq with h | h
  · have : 3 ≤ p := by omega
    have : (3 : ℝ) ≤ p := by exact_mod_cast this
    nlinarith [sq_nonneg ((q : ℝ) - 2)]
  · have : 3 ≤ q := by omega
    have : (3 : ℝ) ≤ q := by exact_mod_cast this
    nlinarith [sq_nonneg ((p : ℝ) - 2)]

theorem dist_line (u v t a b : ℝ) :
    (u * b - v * a) ^ 2 ≤ (a ^ 2 + b ^ 2) * ((u - t * a) ^ 2 + (v - t * b) ^ 2) := by
  nlinarith [sq_nonneg ((u - t * a) * a + (v - t * b) * b)]

theorem sol : ∀ R ε : ℝ, 0 ≤ R → 0 ≤ ε →
    (Blocked R ε ↔ 1 ≤ R ∧
      (if R^2 < 2 then 1 ≤ 2*ε^2 else 1 ≤ 5*ε^2)) := by
  intro R ε hR hε
  constructor
  · intro hB
    -- R ≥ 1
    have hR1 : 1 ≤ R := by
      obtain ⟨p, q, hp, hq, hpq, hn, -⟩ := hB 1 0 (by norm_num) le_rfl (by norm_num)
      have := pt_norm p q hp hq hpq
      nlinarith
    refine ⟨hR1, ?_⟩
    split_ifs with h2
    · obtain ⟨p, q, hp, hq, hpq, hn, t, ht, -, hd⟩ := hB 1 1 (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hx, hy⟩ := pt_ge p q hp hq
      have h2p := hp.two_le
      have h2q := hq.two_le
      -- the point is (1,0) or (0,1)
      have hpl : p ≤ 3 := by
        by_contra hc
        have : (4 : ℝ) ≤ p := by exact_mod_cast (show 4 ≤ p by omega)
        nlinarith
      have hql : q ≤ 3 := by
        by_contra hc
        have : (4 : ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
        nlinarith
      have hpq' : ¬ (p = 3 ∧ q = 3) := by
        rintro ⟨rfl, rfl⟩; norm_num at hn; linarith
      interval_cases p <;> interval_cases q
      all_goals (try simp at hpq)
      all_goals (try simp at hpq')
      all_goals (push_cast at hd; nlinarith [sq_nonneg (2 * t - 1)])
    · obtain ⟨p, q, hp, hq, hpq, hn, t, ht, -, hd⟩ := hB 2 1 (by norm_num) (by norm_num) (by norm_num)
      have hne : (p : ℤ) - 2 - 2 * ((q : ℤ) - 2) ≠ 0 := by
        intro h0
        have hpe : p = 2 * q - 2 := by omega
        have : Even p := ⟨q - 1, by omega⟩
        have := (Nat.Prime.even_iff hp).mp this
        omega
      have h1 : (1 : ℝ) ≤ ((p : ℝ) - 2 - 2 * ((q : ℝ) - 2)) ^ 2 := by
        have : (1 : ℤ) ≤ ((p : ℤ) - 2 - 2 * ((q : ℤ) - 2)) ^ 2 := by
          have := Int.one_le_abs hne
          nlinarith [abs_mul_abs_self ((p : ℤ) - 2 - 2 * ((q : ℤ) - 2)), sq_abs ((p : ℤ) - 2 - 2 * ((q : ℤ) - 2))]
        exact_mod_cast this
      have := dist_line ((p : ℝ) - 2) ((q : ℝ) - 2) t 2 1
      nlinarith
  · rintro ⟨hR1, hc⟩
    intro a b ha hb hab
    split_ifs at hc with h2
    · rcases le_total b a with h | h
      · apply witness a b R ε ha hb hab 3 2 Nat.prime_three Nat.prime_two (Or.inl (by norm_num))
          (by push_cast; nlinarith) (by norm_num) (by norm_num)
        norm_num; nlinarith
      · apply witness a b R ε ha hb hab 2 3 Nat.prime_two Nat.prime_three (Or.inr (by norm_num))
          (by push_cast; nlinarith) (by norm_num) (by norm_num)
        norm_num; nlinarith
    · push_neg at h2
      by_cases hA : 2 * b ≤ a
      · apply witness a b R ε ha hb hab 3 2 Nat.prime_three Nat.prime_two (Or.inl (by norm_num))
          (by push_cast; nlinarith) (by norm_num) (by norm_num)
        norm_num; nlinarith
      by_cases hB : 2 * a ≤ b
      · apply witness a b R ε ha hb hab 2 3 Nat.prime_two Nat.prime_three (Or.inr (by norm_num))
          (by push_cast; nlinarith) (by norm_num) (by norm_num)
        norm_num; nlinarith
      push_neg at hA hB
      apply witness a b R ε ha hb hab 3 3 Nat.prime_three Nat.prime_three (Or.inl (by norm_num))
        (by push_cast; nlinarith) (by norm_num) (by norm_num)
      norm_num
      nlinarith [mul_pos (sub_pos.mpr hA) (sub_pos.mpr hB)]

end OMA.S_mo_210781.W

theorem OMA.solution : type_of% @OMA.S_mo_210781.main := OMA.S_mo_210781.W.sol
