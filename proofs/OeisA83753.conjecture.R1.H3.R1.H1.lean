import OMAReductions.R_OeisA83753_conjecture_R1_H3_R1

namespace OeisA83753H1

private lemma digits_getD_eq (i : ℕ) :
    ∀ m : ℕ, (Nat.digits 10 m).getD i 0 = (m / 10 ^ i) % 10 := by
  induction i with
  | zero =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      simp
  | succ i ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · rw [Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hm)]
      change (Nat.digits 10 (m / 10)).getD i 0 = _
      rw [ih (m / 10), Nat.div_div_eq_div_mul, ← pow_succ']

private lemma getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  induction l₁ generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simp at hi; omega)

private lemma getD_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  induction l₁ generalizing i with
  | nil => simp
  | cons a t ih =>
    cases i with
    | zero => simp at hi
    | succ i =>
      simp only [List.cons_append, List.length_cons] at hi ⊢
      change (t ++ l₂).getD i 0 = l₂.getD (i + 1 - (t.length + 1)) 0
      rw [show i + 1 - (t.length + 1) = i - t.length by omega]
      exact ih (by omega)

private lemma getD_reverse (l : List ℕ) :
    ∀ j, j < l.length → l.reverse.getD j 0 = l.getD (l.length - 1 - j) 0 := by
  induction l with
  | nil => intro j hj; simp at hj
  | cons a t ih =>
    intro j hj
    simp only [List.reverse_cons, List.length_cons] at hj ⊢
    by_cases hjt : j < t.length
    · rw [getD_append_left (by simp; omega), ih j hjt]
      have hsub : t.length + 1 - 1 - j = (t.length - 1 - j) + 1 := by omega
      rw [hsub]; rfl
    · have hjeq : j = t.length := by omega
      subst hjeq
      rw [getD_append_right (by simp)]
      simp

private lemma digits_length_eq :
    ∀ L m : ℕ, 1 ≤ L → 10 ^ (L - 1) ≤ m → m < 10 ^ L → (Nat.digits 10 m).length = L := by
  intro L
  induction L with
  | zero => intro _ h1; omega
  | succ L ih =>
    intro m _ hlo hhi
    simp only [Nat.add_sub_cancel] at hlo
    have hm0 : 0 < m := by
      have : 1 ≤ 10 ^ L := Nat.one_le_pow L 10 (by decide)
      omega
    rw [Nat.digits_def' (by decide) hm0, List.length_cons]
    cases L with
    | zero =>
      have hdiv0 : m / 10 = 0 := Nat.div_eq_of_lt (by simpa using hhi)
      rw [hdiv0]; simp
    | succ L' =>
      have hlo' : 10 ^ L' ≤ m / 10 := by rw [pow_succ] at hlo; omega
      have hhi' : m / 10 < 10 ^ (L' + 1) := by rw [pow_succ] at hhi; omega
      rw [ih (m / 10) (by omega) (by simpa using hlo') hhi']

private lemma not_pal_of_digit_ne {m L j : ℕ} (hL : 1 ≤ L)
    (hlo : 10 ^ (L - 1) ≤ m) (hhi : m < 10 ^ L) (hj : j < L)
    (hne : (m / 10 ^ j) % 10 ≠ (m / 10 ^ (L - 1 - j)) % 10) :
    ¬ OeisA83753.IsDecimalPalindrome m := by
  intro hpal
  have hlen : (Nat.digits 10 m).length = L := digits_length_eq L m hL hlo hhi
  have hget := congrArg (fun l : List ℕ => l.getD j 0) hpal
  rw [getD_reverse (Nat.digits 10 m) j (by omega), hlen, digits_getD_eq, digits_getD_eq] at hget
  exact hne hget

private def checkOnePow (x e L j : ℕ) : Bool :=
  let m := x ^ e
  decide (1 ≤ L) && decide (10 ^ (L - 1) ≤ m) && decide (m < 10 ^ L) &&
  decide (j < L) && ((m / 10 ^ j) % 10 != (m / 10 ^ (L - 1 - j)) % 10)

private lemma checkOnePow_sound {x e L j : ℕ} (h : checkOnePow x e L j = true) :
    ¬ OeisA83753.IsDecimalPalindrome (x ^ e) := by
  unfold checkOnePow at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  exact not_pal_of_digit_ne h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2

private def checkList (x : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (e, L, j) :: rest => checkOnePow x e L j && checkList x rest

private lemma checkList_sound (x : ℕ) :
    ∀ (ws : List (ℕ × ℕ × ℕ)), checkList x ws = true →
      ∀ e L j, (e, L, j) ∈ ws → ¬ OeisA83753.IsDecimalPalindrome (x ^ e)
  | [], _, _, _, _, h => by cases h
  | (e0, L0, j0) :: rest, hchk, e, L, j, hmem => by
    simp only [checkList, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | htail
    · injection heq with he1 hrest
      injection hrest with hL1 hj1
      subst he1; subst hL1; subst hj1
      exact checkOnePow_sound hchk.1
    · exact checkList_sound x rest hchk.2 e L j htail

private def memNat (a : ℕ) : List ℕ → Bool
  | [] => false
  | b :: rest => (a == b) || memNat a rest

private lemma memNat_sound : ∀ (a : ℕ) (l : List ℕ), memNat a l = true → a ∈ l
  | _, [], h => by simp [memNat] at h
  | a, b :: rest, h => by
    simp only [memNat, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | htail
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr (memNat_sound a rest htail))

private lemma checkList_all_exps (x : ℕ) (ws : List (ℕ × ℕ × ℕ)) (hchk : checkList x ws = true)
    (e : ℕ) (hex : memNat e (ws.map Prod.fst) = true) :
    ¬ OeisA83753.IsDecimalPalindrome (x ^ e) := by
  have hmem : e ∈ ws.map Prod.fst := memNat_sound e _ hex
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨e', L, j⟩, hm, rfl⟩
  exact checkList_sound x ws hchk e' L j hm

private def w1 : List (ℕ × ℕ × ℕ) := [(5, 6, 1), (6, 7, 1), (7, 8, 1), (8, 9, 0), (9, 10, 0), (11, 12, 0), (13, 14, 0), (17, 18, 0), (19, 20, 0)]
private lemma chk1 : checkList 11 w1 = true := by decide +kernel
private lemma exps1 : w1.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w2 : List (ℕ × ℕ × ℕ) := [(5, 7, 0), (6, 9, 0), (7, 10, 0), (8, 11, 0), (9, 13, 0), (11, 15, 0), (13, 18, 1), (17, 23, 0), (19, 26, 0)]
private lemma chk2 : checkList 22 w2 = true := by decide +kernel
private lemma exps2 : w2.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w3 : List (ℕ × ℕ × ℕ) := [(5, 8, 2), (6, 10, 0), (7, 11, 0), (8, 13, 2), (9, 14, 0), (11, 17, 0), (13, 20, 0), (17, 26, 0), (19, 29, 1)]
private lemma chk3 : checkList 33 w3 = true := by decide +kernel
private lemma exps3 : w3.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w4 : List (ℕ × ℕ × ℕ) := [(5, 9, 0), (6, 10, 0), (7, 12, 0), (8, 14, 0), (9, 15, 0), (11, 19, 0), (13, 22, 0), (17, 28, 0), (19, 32, 0)]
private lemma chk4 : checkList 44 w4 = true := by decide +kernel
private lemma exps4 : w4.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w5 : List (ℕ × ℕ × ℕ) := [(5, 9, 1), (6, 11, 0), (7, 13, 0), (8, 14, 0), (9, 16, 0), (11, 20, 0), (13, 23, 0), (17, 30, 0), (19, 34, 0)]
private lemma chk5 : checkList 55 w5 = true := by decide +kernel
private lemma exps5 : w5.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w6 : List (ℕ × ℕ × ℕ) := [(5, 10, 0), (6, 11, 0), (7, 13, 0), (8, 15, 0), (9, 17, 0), (11, 21, 0), (13, 24, 0), (17, 31, 0), (19, 35, 0)]
private lemma chk6 : checkList 66 w6 = true := by decide +kernel
private lemma exps6 : w6.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w7 : List (ℕ × ℕ × ℕ) := [(5, 10, 0), (6, 12, 0), (7, 14, 0), (8, 16, 1), (9, 17, 0), (11, 21, 0), (13, 25, 0), (17, 33, 0), (19, 36, 0)]
private lemma chk7 : checkList 77 w7 = true := by decide +kernel
private lemma exps7 : w7.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w8 : List (ℕ × ℕ × ℕ) := [(5, 10, 0), (6, 12, 1), (7, 14, 0), (8, 16, 0), (9, 18, 0), (11, 22, 1), (13, 26, 0), (17, 34, 0), (19, 37, 0)]
private lemma chk8 : checkList 88 w8 = true := by decide +kernel
private lemma exps8 : w8.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w9 : List (ℕ × ℕ × ℕ) := [(5, 10, 1), (6, 12, 0), (7, 14, 1), (8, 16, 0), (9, 18, 1), (11, 22, 0), (13, 26, 0), (17, 34, 0), (19, 38, 0)]
private lemma chk9 : checkList 99 w9 = true := by decide +kernel
private lemma exps9 : w9.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w10 : List (ℕ × ℕ × ℕ) := [(5, 11, 0), (6, 13, 0), (7, 15, 0), (8, 17, 0), (9, 19, 0), (11, 23, 0), (13, 27, 0), (17, 35, 0), (19, 39, 0)]
private lemma chk10 : checkList 110 w10 = true := by decide +kernel
private lemma exps10 : w10.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w11 : List (ℕ × ℕ × ℕ) := [(5, 11, 0), (6, 13, 0), (7, 15, 0), (8, 17, 0), (9, 19, 0), (11, 23, 0), (13, 28, 1), (17, 36, 0), (19, 40, 0)]
private lemma chk11 : checkList 121 w11 = true := by decide +kernel
private lemma exps11 : w11.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w12 : List (ℕ × ℕ × ℕ) := [(5, 11, 0), (6, 13, 0), (7, 15, 0), (8, 17, 0), (9, 20, 0), (11, 24, 0), (13, 28, 0), (17, 37, 0), (19, 41, 0)]
private lemma chk12 : checkList 132 w12 = true := by decide +kernel
private lemma exps12 : w12.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w13 : List (ℕ × ℕ × ℕ) := [(5, 11, 0), (6, 13, 0), (7, 16, 0), (8, 18, 1), (9, 20, 0), (11, 24, 0), (13, 29, 0), (17, 37, 0), (19, 41, 0)]
private lemma chk13 : checkList 143 w13 = true := by decide +kernel
private lemma exps13 : w13.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w14 : List (ℕ × ℕ × ℕ) := [(5, 11, 0), (6, 14, 0), (7, 16, 0), (8, 18, 0), (9, 20, 1), (11, 25, 0), (13, 29, 0), (17, 38, 0), (19, 42, 0)]
private lemma chk14 : checkList 154 w14 = true := by decide +kernel
private lemma exps14 : w14.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w15 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 14, 0), (7, 16, 0), (8, 18, 1), (9, 20, 0), (11, 25, 0), (13, 29, 0), (17, 38, 0), (19, 43, 0)]
private lemma chk15 : checkList 165 w15 = true := by decide +kernel
private lemma exps15 : w15.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w16 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 14, 0), (7, 16, 0), (8, 18, 0), (9, 21, 0), (11, 25, 0), (13, 30, 0), (17, 39, 0), (19, 43, 0)]
private lemma chk16 : checkList 176 w16 = true := by decide +kernel
private lemma exps16 : w16.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w17 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 14, 0), (7, 16, 0), (8, 19, 1), (9, 21, 0), (11, 25, 0), (13, 30, 0), (17, 39, 0), (19, 44, 0)]
private lemma chk17 : checkList 187 w17 = true := by decide +kernel
private lemma exps17 : w17.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w18 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 14, 0), (7, 17, 0), (8, 19, 0), (9, 21, 0), (11, 26, 0), (13, 30, 0), (17, 40, 0), (19, 44, 0)]
private lemma chk18 : checkList 198 w18 = true := by decide +kernel
private lemma exps18 : w18.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w19 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 14, 0), (7, 17, 0), (8, 19, 0), (9, 21, 0), (11, 26, 0), (13, 31, 0), (17, 40, 0), (19, 45, 0)]
private lemma chk19 : checkList 209 w19 = true := by decide +kernel
private lemma exps19 : w19.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl
private def w20 : List (ℕ × ℕ × ℕ) := [(5, 12, 0), (6, 15, 0), (7, 17, 0), (8, 19, 0), (9, 22, 0), (11, 26, 0), (13, 31, 0), (17, 40, 0), (19, 45, 0)]
private lemma chk20 : checkList 220 w20 = true := by decide +kernel
private lemma exps20 : w20.map Prod.fst = [5, 6, 7, 8, 9, 11, 13, 17, 19] := rfl

end OeisA83753H1

theorem OMA.solution : OMA.R_OeisA83753_conjecture_R1_H3_R1.H1 := by
  intro x e hx h11 hx220 he _
  obtain ⟨q, rfl⟩ := h11
  have hq1 : 1 ≤ q := by omega
  have hq20 : q ≤ 20 := by omega
  have he_mem : OeisA83753H1.memNat e ([5, 6, 7, 8, 9, 11, 13, 17, 19] : List ℕ) = true := by
    rcases he with ⟨hp, h5, h19⟩ | rfl | rfl | rfl
    · interval_cases e <;> first | decide | exact absurd hp (by decide)
    · decide
    · decide
    · decide
  interval_cases q
  · exact OeisA83753H1.checkList_all_exps 11 OeisA83753H1.w1 OeisA83753H1.chk1 e (by rw [OeisA83753H1.exps1]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 22 OeisA83753H1.w2 OeisA83753H1.chk2 e (by rw [OeisA83753H1.exps2]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 33 OeisA83753H1.w3 OeisA83753H1.chk3 e (by rw [OeisA83753H1.exps3]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 44 OeisA83753H1.w4 OeisA83753H1.chk4 e (by rw [OeisA83753H1.exps4]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 55 OeisA83753H1.w5 OeisA83753H1.chk5 e (by rw [OeisA83753H1.exps5]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 66 OeisA83753H1.w6 OeisA83753H1.chk6 e (by rw [OeisA83753H1.exps6]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 77 OeisA83753H1.w7 OeisA83753H1.chk7 e (by rw [OeisA83753H1.exps7]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 88 OeisA83753H1.w8 OeisA83753H1.chk8 e (by rw [OeisA83753H1.exps8]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 99 OeisA83753H1.w9 OeisA83753H1.chk9 e (by rw [OeisA83753H1.exps9]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 110 OeisA83753H1.w10 OeisA83753H1.chk10 e (by rw [OeisA83753H1.exps10]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 121 OeisA83753H1.w11 OeisA83753H1.chk11 e (by rw [OeisA83753H1.exps11]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 132 OeisA83753H1.w12 OeisA83753H1.chk12 e (by rw [OeisA83753H1.exps12]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 143 OeisA83753H1.w13 OeisA83753H1.chk13 e (by rw [OeisA83753H1.exps13]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 154 OeisA83753H1.w14 OeisA83753H1.chk14 e (by rw [OeisA83753H1.exps14]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 165 OeisA83753H1.w15 OeisA83753H1.chk15 e (by rw [OeisA83753H1.exps15]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 176 OeisA83753H1.w16 OeisA83753H1.chk16 e (by rw [OeisA83753H1.exps16]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 187 OeisA83753H1.w17 OeisA83753H1.chk17 e (by rw [OeisA83753H1.exps17]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 198 OeisA83753H1.w18 OeisA83753H1.chk18 e (by rw [OeisA83753H1.exps18]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 209 OeisA83753H1.w19 OeisA83753H1.chk19 e (by rw [OeisA83753H1.exps19]; exact he_mem)
  · exact OeisA83753H1.checkList_all_exps 220 OeisA83753H1.w20 OeisA83753H1.chk20 e (by rw [OeisA83753H1.exps20]; exact he_mem)
