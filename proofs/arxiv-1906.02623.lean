import OMAStatements.S_arxiv_1906_02623

-- Proof against a statement another account has sent (pull request 133992); not merged yet.

open Matrix

theorem OMA.arx190602623_step (n : ℕ) :
    (OMA.S_arxiv_1906_02623.binomMatrix (n + 1)).det = (OMA.S_arxiv_1906_02623.binomMatrix n).det := by
  set A := OMA.S_arxiv_1906_02623.binomMatrix (n + 1) with hA
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ := of fun i j => (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : ℤ)
  let C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    of fun i j => if (i : ℕ) = 0 then 1 else ((((i : ℕ) - 1 + (j : ℕ)).choose (i : ℕ) : ℕ) : ℤ)
  have hAB : A.det = B.det := by
    refine det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1) ?_ ?_
    · intro i
      simp [hA, B, OMA.S_arxiv_1906_02623.binomMatrix]
    · intro i j
      simp only [hA, B, OMA.S_arxiv_1906_02623.binomMatrix, of_apply, Fin.val_succ, Fin.coe_castSucc, one_mul]
      have : (i : ℕ) + 1 + ((j : ℕ) + 1) = ((i : ℕ) + 1 + (j : ℕ)) + 1 := by ring
      rw [this, Nat.choose_succ_succ]
      have h2 : (i : ℕ) + ((j : ℕ) + 1) = (i : ℕ) + 1 + (j : ℕ) := by ring
      rw [h2]
      push_cast
      ring
  have hBC : B.det = C.det := by
    refine det_eq_of_forall_row_eq_smul_add_pred (fun _ => 1) ?_ ?_
    · intro j
      simp [B, C]
    · intro i j
      simp only [B, C, of_apply, Fin.val_succ, Fin.coe_castSucc, one_mul]
      simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have : (i : ℕ) + 1 + (j : ℕ) = ((i : ℕ) + (j : ℕ)) + 1 := by ring
      rw [this, Nat.choose_succ_succ]
      push_cast
      ring
  have hC : C.det = (OMA.S_arxiv_1906_02623.binomMatrix n).det := by
    rw [det_succ_column_zero, Fin.sum_univ_succ]
    have hz : ∀ i : Fin n, C i.succ 0 = 0 := by
      intro i
      simp [C, Nat.choose_eq_zero_of_lt]
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero, add_zero]
    have h0 : C 0 0 = 1 := by simp [C]
    rw [h0, Fin.succAbove_zero]
    simp only [Fin.val_zero, pow_zero, one_mul]
    congr 1
    ext i j
    simp only [C, submatrix_apply, of_apply, Fin.val_succ, OMA.S_arxiv_1906_02623.binomMatrix]
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    have : (i : ℕ) + ((j : ℕ) + 1) = (i : ℕ) + 1 + (j : ℕ) := by ring
    rw [this]
  rw [hAB, hBC, hC]

theorem OMA.solution : type_of% @OMA.S_arxiv_1906_02623.main := by
  have h : ∀ m : ℕ, (OMA.S_arxiv_1906_02623.binomMatrix m).det = 1 := by
    intro m
    induction m with
    | zero => simp
    | succ k ih => rw [OMA.arx190602623_step]; exact ih
  exact fun n _ => h n
