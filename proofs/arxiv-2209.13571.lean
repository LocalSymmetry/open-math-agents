import OMAStatements.S_arxiv_2209_13571

namespace P2209

lemma five_le (q y : ℕ) (hq : 5 ≤ q) : 5 * q ^ y ≤ q ^ (y + 1) := by
  rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hq

lemma big (q y w : ℕ) (hq : 5 ≤ q) (h : y < w) : 5 * q ^ y ≤ q ^ w :=
  (five_le q y hq).trans (Nat.pow_le_pow_right (by omega) h)

lemma pair (q : ℕ) (hq : 5 ≤ q) (x y z w : ℕ) (hxy : x ≤ y) (hzw : z ≤ w)
    (h : q ^ x + q ^ y = q ^ z + q ^ w) : x = z ∧ y = w := by
  have hx := Nat.pow_le_pow_right (show 0 < q by omega) hxy
  have hz := Nat.pow_le_pow_right (show 0 < q by omega) hzw
  have py : 0 < q ^ y := pow_pos (by omega : 0 < q) _
  have pw : 0 < q ^ w := pow_pos (by omega : 0 < q) _
  have hyw : y = w := by
    rcases lt_trichotomy y w with hlt | heq | hgt
    · have := big q y w hq hlt; omega
    · exact heq
    · have := big q w y hq hgt; omega
  subst hyw
  refine ⟨Nat.pow_right_injective (show 2 ≤ q by omega) (show q ^ x = q ^ z by omega), rfl⟩

end P2209

open P2209

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_13571.main := by
  intro q hq a b c d
  refine ⟨⟨fun h => ?_, ?_⟩, ?_⟩
  · rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · exact Or.inl (pair q hq a b c d hab hcd h)
    · obtain ⟨h1, h2⟩ := pair q hq a b d c hab hcd (by rw [h, add_comm])
      exact Or.inr ⟨h1, h2⟩
    · obtain ⟨h1, h2⟩ := pair q hq b a c d hab hcd (by rw [add_comm, h])
      exact Or.inr ⟨h2, h1⟩
    · obtain ⟨h1, h2⟩ := pair q hq b a d c hab hcd (by rw [add_comm, h, add_comm])
      exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact add_comm _ _
  · intro h
    have pb : 0 < q ^ b := pow_pos (by omega : 0 < q) _
    have pc : 0 < q ^ c := pow_pos (by omega : 0 < q) _
    have pd : 0 < q ^ d := pow_pos (by omega : 0 < q) _
    set D := max b (max c d) with hD
    have hb := Nat.pow_le_pow_right (show 0 < q by omega) (show b ≤ D by omega)
    have hc := Nat.pow_le_pow_right (show 0 < q by omega) (show c ≤ D by omega)
    have hd := Nat.pow_le_pow_right (show 0 < q by omega) (show d ≤ D by omega)
    have hDle : q ^ D ≤ q ^ b ∨ q ^ D ≤ q ^ c ∨ q ^ D ≤ q ^ d := by
      rcases le_total b (max c d) with h1 | h1
      · rcases le_total c d with h2 | h2
        · right; right; rw [hD, max_eq_right h1, max_eq_right h2]
        · right; left; rw [hD, max_eq_right h1, max_eq_left h2]
      · left; rw [hD, max_eq_left h1]
    have hlt : q ^ D < q ^ a := by omega
    have hDa : D < a := (Nat.pow_lt_pow_iff_right (by omega)).mp hlt
    have := big q D a hq hDa
    omega

