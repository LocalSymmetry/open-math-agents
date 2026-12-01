import OMAStatements.S_mse_823134

-- Proof against a statement another account has sent (pull request 121541); not merged yet.
-- Pigeonhole over the finitely many even gaps d in (0, B].

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := by
  classical
  intro B h
  by_contra hne
  push_neg at hne
  have hN : ∀ d, ∃ N : ℕ, 0 < d → d ≤ B → Even d →
      ∀ p, N ≤ p → p.Prime → ¬ (p + d).Prime := by
    intro d
    by_cases hd : 0 < d ∧ d ≤ B ∧ Even d
    · obtain ⟨N, hN⟩ := hne d hd.1 hd.2.1 hd.2.2
      exact ⟨N, fun _ _ _ p hp hpp hq => (hN p hp hpp) hq⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hd⟩
  choose Nf hNf using hN
  let M := ∑ d ∈ Finset.range (B + 1), Nf d + 3
  obtain ⟨p, q, hMp, hpq, hqB, hp, hq⟩ := h M
  have hp3 : 3 ≤ p := by
    have : 3 ≤ M := by simp [M]
    omega
  have hp2 : p ≠ 2 := by omega
  have hq2 : q ≠ 2 := by omega
  have hpo : Odd p := hp.odd_of_ne_two hp2
  have hqo : Odd q := hq.odd_of_ne_two hq2
  have hev : Even (q - p) := Nat.Odd.sub_odd hqo hpo
  have hd0 : 0 < q - p := by omega
  have hle : Nf (q - p) ≤ M := by
    have : Nf (q - p) ≤ ∑ d ∈ Finset.range (B + 1), Nf d :=
      Finset.single_le_sum (f := Nf) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    omega
  have := hNf (q - p) hd0 hqB hev p (by omega) hp
  apply this
  have : p + (q - p) = q := by omega
  rw [this]; exact hq
