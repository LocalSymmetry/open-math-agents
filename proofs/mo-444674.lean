import OMAStatements.S_mo_444674
import Mathlib

open scoped Matrix


def Pm : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 2, -1]
noncomputable def Pi' : Matrix (Fin 2) (Fin 2) ℂ := !![1/3, 1/3; 2/3, -1/3]

theorem P_mul : Pm * Pi' = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Pm, Pi', Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

theorem P_inv : Pm⁻¹ = Pi' := Matrix.inv_eq_right_inv P_mul

theorem P_unit : IsUnit Pm := by
  rw [Matrix.isUnit_iff_isUnit_det]
  simp [Pm, Matrix.det_fin_two]
  norm_num

theorem conj_eq (t : ℂ) : t • OMA.S_mo_444674.systemMatrix = Pm * Matrix.diagonal ![2 * t, -t] * Pm⁻¹ := by
  rw [P_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Pm, Pi', OMA.S_mo_444674.systemMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.vecMul_diagonal] <;> ring

theorem exp_formula (t : ℂ) (z : Fin 2 → ℂ) :
    NormedSpace.exp (t • OMA.S_mo_444674.systemMatrix) *ᵥ z =
      ![(Complex.exp (2 * t) * (z 0 + z 1) + Complex.exp (-t) * (2 * z 0 - z 1)) / 3,
        (2 * Complex.exp (2 * t) * (z 0 + z 1) - Complex.exp (-t) * (2 * z 0 - z 1)) / 3] := by
  rw [conj_eq, Matrix.exp_conj _ _ P_unit, Matrix.exp_diagonal, P_inv]
  ext i
  fin_cases i <;>
    simp [Pm, Pi', Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_diagonal, Matrix.vecMul_diagonal, Pi.coe_exp, dotProduct,
      ← Complex.exp_eq_exp_ℂ] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_444674.main := by
  intro z₀ hc
  set u₀ := z₀ 0 + z₀ 1 with hu₀
  set v₀ := 2 * z₀ 0 - z₀ 1 with hv₀
  have hcub : OMA.S_mo_444674.cubic z₀ = v₀ ^ 2 * u₀ := rfl
  have hv0 : v₀ ≠ 0 := by
    intro h; apply hc; rw [hcub, h]; ring
  ext z
  simp only [Set.mem_range, Set.mem_setOf_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [exp_formula]
    simp only [OMA.S_mo_444674.cubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have e : Complex.exp (-t) ^ 2 * Complex.exp (2 * t) = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; push_cast; ring_nf; simp
    linear_combination ((2 * z₀ 0 - z₀ 1) ^ 2 * (z₀ 0 + z₀ 1)) * e
  · intro hz
    set u := z 0 + z 1 with hu
    set v := 2 * z 0 - z 1 with hv
    have hzc : v ^ 2 * u = v₀ ^ 2 * u₀ := by rw [← hcub, ← hz]; rfl
    have hvne : v ≠ 0 := by
      intro h; apply hc; rw [hcub, ← hzc, h]; ring
    refine ⟨-Complex.log (v / v₀), ?_⟩
    have h1 : Complex.exp (-(-Complex.log (v / v₀))) = v / v₀ := by
      rw [neg_neg, Complex.exp_log (div_ne_zero hvne hv0)]
    have h2 : Complex.exp (2 * -Complex.log (v / v₀)) = (v₀ / v) ^ 2 := by
      rw [show (2 : ℂ) * -Complex.log (v / v₀) = -(2 * Complex.log (v / v₀)) by ring,
        Complex.exp_neg, show (2 : ℂ) * Complex.log (v / v₀) = ((2 : ℕ) : ℂ) * Complex.log (v / v₀) by norm_num,
        Complex.exp_nat_mul, Complex.exp_log (div_ne_zero hvne hv0)]
      field_simp
    rw [exp_formula, h1, h2]
    have hA : (v₀ / v) ^ 2 * u₀ = u := by
      field_simp
      linear_combination hzc.symm
    have hB : v / v₀ * v₀ = v := by field_simp
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [← hu₀, ← hv₀, hA, hB, hu, hv]; ring
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
      rw [← hu₀, ← hv₀, mul_assoc, hA, hB, hu, hv]; ring
