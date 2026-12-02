import OMAStatements.S_mo_79322
import Mathlib

theorem OMA.P_mo_79322_mem (n : ℕ) (hn : 0 < n) (d : ℕ) :
    d ∈ OMA.S_mo_79322.pairedDivisors n ↔ d ∣ n := by
  unfold OMA.S_mo_79322.pairedDivisors
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro (⟨_, h⟩ | ⟨e, ⟨_, he⟩, rfl⟩)
    · exact h
    · exact Nat.div_dvd_of_dvd he
  · intro hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hn
    by_cases hs : d ≤ n.sqrt
    · exact Or.inl ⟨⟨hd0, hs⟩, hd⟩
    · right
      obtain ⟨e, he⟩ := hd
      have he0 : 0 < e := by
        rcases Nat.eq_zero_or_pos e with h | h
        · rw [h, mul_zero] at he; omega
        · exact h
      refine ⟨e, ⟨⟨he0, ?_⟩, ⟨d, by rw [he]; ring⟩⟩, ?_⟩
      · by_contra hc
        push_neg at hc
        have h1 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
        have h2 : n.sqrt + 1 ≤ d := by omega
        have h3 : n.sqrt + 1 ≤ e := by omega
        have : (n.sqrt + 1) * (n.sqrt + 1) ≤ d * e := Nat.mul_le_mul h2 h3
        rw [← he] at this
        exact absurd (lt_of_lt_of_le h1 this) (lt_irrefl n)
      · rw [he, Nat.mul_div_cancel _ he0]

theorem OMA.solution : type_of% @OMA.S_mo_79322.main := by
  intro n m hn
  have mem := OMA.P_mo_79322_mem n hn
  refine ⟨mem, fun h => ?_, fun h => ?_⟩
  · have hm := Finset.max'_mem _ h
    rw [Finset.mem_filter] at hm
    refine ⟨⟨(mem _).mp hm.1, hm.2⟩, fun d hd => ?_⟩
    exact Finset.le_max' _ d (Finset.mem_filter.mpr ⟨(mem d).mpr hd.1, hd.2⟩)
  · have hm := Finset.min'_mem _ h
    rw [Finset.mem_filter] at hm
    refine ⟨⟨(mem _).mp hm.1, hm.2⟩, fun d hd => ?_⟩
    exact Finset.min'_le _ d (Finset.mem_filter.mpr ⟨(mem d).mpr hd.1, hd.2⟩)
