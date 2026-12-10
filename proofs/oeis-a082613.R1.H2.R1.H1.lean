import OMAReductions.R_oeis_a082613_R1_H2_R1

namespace OMA.P_oeis_a082613_R1_H2_R1_H1

open OMA.S_oeis_a082613

private theorem of_witness {n p P a b y : ℕ}
    (hlo : a ≤ n) (hhi : n ≤ b)
    (hp : p ∈ ({5, 7, 11, 13, 17, 19} : Finset ℕ))
    (hP : 0 < P) (hpdiv : p ^ n ∣ P)
    (hw : 0 < y ∧ (Nat.digits 10 y).reverse = Nat.digits 10 y ∧ 2 ^ b ∣ y ∧ y ≤ 5 ^ a) :
    ∃ z : ℕ, 0 < z ∧ IsDecimalPalindrome z ∧ 2 ^ n ∣ z ∧ z ≤ P := by
  have hp5 : 5 ≤ p := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    omega
  refine ⟨y, hw.1, hw.2.1, (Nat.pow_dvd_pow 2 hhi).trans hw.2.2.1, ?_⟩
  exact hw.2.2.2.trans ((Nat.pow_le_pow_right (by decide : 0 < 5) hlo).trans
    ((Nat.pow_le_pow_left hp5 n).trans (Nat.le_of_dvd hP hpdiv)))

private theorem w1 :
    0 < 428734556671704306603407176655437824 ∧
    (Nat.digits 10 428734556671704306603407176655437824).reverse = Nat.digits 10 428734556671704306603407176655437824 ∧
    2 ^ 58 ∣ 428734556671704306603407176655437824 ∧
    428734556671704306603407176655437824 ≤ 5 ^ 51 := by
  decide +kernel

private theorem w2 :
    0 < 61632473431895548395459384559813437423616 ∧
    (Nat.digits 10 61632473431895548395459384559813437423616).reverse = Nat.digits 10 61632473431895548395459384559813437423616 ∧
    2 ^ 65 ∣ 61632473431895548395459384559813437423616 ∧
    61632473431895548395459384559813437423616 ≤ 5 ^ 59 := by
  decide +kernel

private theorem w3 :
    0 < 6923265442253660697743553477960663522445623296 ∧
    (Nat.digits 10 6923265442253660697743553477960663522445623296).reverse = Nat.digits 10 6923265442253660697743553477960663522445623296 ∧
    2 ^ 73 ∣ 6923265442253660697743553477960663522445623296 ∧
    6923265442253660697743553477960663522445623296 ≤ 5 ^ 66 := by
  decide +kernel

private theorem w4 :
    0 < 462724672534565711537117666711735117565435276427264 ∧
    (Nat.digits 10 462724672534565711537117666711735117565435276427264).reverse = Nat.digits 10 462724672534565711537117666711735117565435276427264 ∧
    2 ^ 80 ∣ 462724672534565711537117666711735117565435276427264 ∧
    462724672534565711537117666711735117565435276427264 ≤ 5 ^ 74 := by
  decide +kernel

private theorem main_H1 : OMA.R_oeis_a082613_R1_H2_R1.H1 := by
  intro n p P hgt hle hp hP _ _ hpdiv
  by_cases h1 : n ≤ 58
  · exact of_witness (by omega : 51 ≤ n) h1 hp hP hpdiv w1
  by_cases h2 : n ≤ 65
  · exact of_witness (by omega : 59 ≤ n) h2 hp hP hpdiv w2
  by_cases h3 : n ≤ 73
  · exact of_witness (by omega : 66 ≤ n) h3 hp hP hpdiv w3
  exact of_witness (by omega : 74 ≤ n) hle hp hP hpdiv w4

end OMA.P_oeis_a082613_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a082613_R1_H2_R1.H1 :=
  OMA.P_oeis_a082613_R1_H2_R1_H1.main_H1
