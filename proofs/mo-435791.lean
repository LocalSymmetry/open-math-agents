import OMAStatements.S_mo_435791

open scoped Matrix

namespace OMA435791

open OMA.S_mo_435791

theorem conj_conj (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) : entryConj n (entryConj n z) = z := by
  ext i j
  simp [entryConj]

def pw {n : ℕ} (s : Finset (Fin n)) (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ s then A i j else B i j

theorem det_split (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    (A + B).det = ∑ s : Finset (Fin n), (pw s A B).det := by
  have h := (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).toMultilinearMap.map_add_univ A B
  refine h.trans (Finset.sum_congr rfl fun s _ => ?_)
  show Matrix.det _ = Matrix.det _
  congr 1
  ext i j
  by_cases hi : i ∈ s <;> simp [pw, Finset.piecewise, hi]

theorem cand_eq (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) (s : Finset (Fin n)) :
    rowCandidate z s = Matrix.diagonal (fun i => if i ∈ s then (1 : ℂ) else Complex.I) *
      pw s (1 + entryConj n z) (1 - entryConj n z) := by
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases hi : i ∈ s
  · simp [rowCandidate, pw, hi]
  · simp [rowCandidate, pw, hi]
theorem part1 (n : ℕ) (z : Matrix (Fin n) (Fin n) ℂ) (hz : z * entryConj n z = 1) :
    ∃ s : Finset (Fin n), (rowCandidate z s).det ≠ 0 ∧
        entryConj n (rowCandidate z s) = rowCandidate z s * z := by
  have hz' : entryConj n z * z = 1 := by first | exact mul_eq_one_comm.mp hz
  have hsum : (1 + entryConj n z + (1 - entryConj n z)).det ≠ 0 := by
    have : (1 + entryConj n z + (1 - entryConj n z)) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [two_smul]; abel
    rw [this, Matrix.det_smul, Matrix.det_one]
    simp
  rw [det_split] at hsum
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨s, ?_, ?_⟩
  · rw [cand_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero ?_ hs
    rw [Finset.prod_ne_zero_iff]
    intro i _
    split_ifs
    · exact one_ne_zero
    · exact Complex.I_ne_zero
  · have hA : entryConj n (1 + entryConj n z) = (1 + entryConj n z) * z := by
      rw [map_add, map_one, conj_conj, add_mul, one_mul, hz', add_comm]
    have hB : entryConj n (1 - entryConj n z) = -((1 - entryConj n z) * z) := by
      rw [map_sub, map_one, conj_conj, sub_mul, one_mul, hz']
      abel
    ext i j
    have eA := congrFun (congrFun hA i) j
    have eB := congrFun (congrFun hB i) j
    simp only [entryConj, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.mul_apply,
      rowCandidate, Matrix.of_apply, Matrix.neg_apply] at eA eB ⊢
    by_cases hi : i ∈ s
    · simp only [hi, if_true]
      exact eA
    · simp only [hi, if_false]
      rw [map_mul, Complex.conj_I, eB, neg_mul_neg, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring

end OMA435791

open OMA.S_mo_435791

theorem OMA.solution : type_of% @OMA.S_mo_435791.main := by
  refine ⟨OMA435791.part1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rowCandidate, entryConj]

