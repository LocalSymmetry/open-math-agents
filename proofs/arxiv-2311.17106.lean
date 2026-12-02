import OMAStatements.S_arxiv_2311_17106

-- Proof against a statement another account has sent (pull request 134470); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2311_17106.main)`.

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_17106.main := by
  intro e m he hm a b c d hb0 hbe hd0 hdm
  constructor
  · rintro ⟨h1, h2⟩
    simp only [OMA.S_arxiv_2311_17106.qme, OMA.S_arxiv_2311_17106.rme] at h1 h2
    subst h1
    subst h2
    have h3 := Int.mul_ediv_add_emod a (m : ℤ)
    linear_combination (-(e : ℤ)) * h3
  · intro hcop h
    have hmd : (m : ℤ) ∣ (a - d) * e := ⟨c - b, by linear_combination h⟩
    have hc' : IsCoprime (m : ℤ) (e : ℤ) := (Nat.isCoprime_iff_coprime.mpr hcop).symm
    have hdiv : (m : ℤ) ∣ a - d := hc'.dvd_of_dvd_mul_right hmd
    have hd : a % m = d := by
      have h4 : a % (m : ℤ) = d % m :=
        Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdiv)
      rw [h4, Int.emod_eq_of_lt hd0 (by exact_mod_cast hdm)]
    refine ⟨?_, hd⟩
    simp only [OMA.S_arxiv_2311_17106.qme]
    have h3 := Int.mul_ediv_add_emod a (m : ℤ)
    rw [hd] at h3
    have h5 : (m : ℤ) * (e * (a / m) + b) = m * c := by linear_combination h + (e : ℤ) * h3
    exact mul_left_cancel₀ (by exact_mod_cast hm.ne') h5
