import OMAStatements.S_mo_326055

-- Disproof against pending statement mo-326055 (pull request 119575), faithful to MO 326055.
-- Counterexample: k = Q, n = 3, p = 0, phi : Q[x,y,z] -> Q[] sending x,y,z to 0,
-- f = [x*(z-1), y*(z-1), z]. Then every f_i lies in (x,y,z), span(f) = (x,y,z) = ker(phi),
-- yet y*(z-1) is a zero divisor modulo x*(z-1) (annihilating x, which is nonzero mod x*(z-1)).

namespace Mo326055Disproof

open MvPolynomial
open scoped Pointwise

abbrev R := MvPolynomial (Fin 3) ℚ
abbrev S := MvPolynomial (Fin 0) ℚ

noncomputable def phi : R →ₐ[ℚ] S :=
  MvPolynomial.aeval (fun _ : Fin 3 => (0 : S))

lemma phi_surjective : Function.Surjective phi := by
  intro q
  refine ⟨MvPolynomial.C (MvPolynomial.coeff 0 q), ?_⟩
  have hphiC : phi (MvPolynomial.C (MvPolynomial.coeff 0 q)) =
      MvPolynomial.C (MvPolynomial.coeff 0 q) := by
    simp [phi]
  rw [hphiC]
  ext d
  have hd : d = 0 := by
    ext i
    exact Fin.elim0 i
  subst hd
  simp [MvPolynomial.coeff_C]

noncomputable def f : Fin 3 → R
  | ⟨0, _⟩ => X 0 * (X 2 - 1)
  | ⟨1, _⟩ => X 1 * (X 2 - 1)
  | ⟨2, _⟩ => X 2

lemma f_mem_X_span : ∀ i : Fin 3, f i ∈ Ideal.span (Set.range (X : Fin 3 → R)) := by
  intro i
  fin_cases i
  · change X 0 * (X 2 - 1) ∈ Ideal.span (Set.range (X : Fin 3 → R))
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩)
  · change X 1 * (X 2 - 1) ∈ Ideal.span (Set.range (X : Fin 3 → R))
    rw [mul_comm]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩)
  · change X 2 ∈ Ideal.span (Set.range (X : Fin 3 → R))
    exact Ideal.subset_span ⟨2, rfl⟩

lemma sub_eval_zero_mem_X_span (q : R) :
    q - MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) q) ∈
      Ideal.span (Set.range (X : Fin 3 → R)) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp
  | add p r ihp ihr =>
    have h : (p + r) - MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) (p + r)) =
        (p - MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) p)) +
        (r - MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) r)) := by
      simp [map_add]
      ring
    rw [h]
    exact Ideal.add_mem _ ihp ihr
  | mul_X p i _ =>
    have hc : MvPolynomial.eval (0 : Fin 3 → ℚ) (p * X i) = 0 := by
      simp
    rw [hc, map_zero, sub_zero]
    exact Ideal.mul_mem_left _ p (Ideal.subset_span ⟨i, rfl⟩)

lemma X_span_eq_ker : Ideal.span (Set.range (X : Fin 3 → R)) = RingHom.ker phi := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [phi, RingHom.mem_ker]
  · intro q hq
    have hq0 : phi q = 0 := hq
    have hsub := sub_eval_zero_mem_X_span q
    have hsub_ker : phi (q - MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) q)) = 0 := by
      have hle : Ideal.span (Set.range (X : Fin 3 → R)) ≤ RingHom.ker phi := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [phi, RingHom.mem_ker]
      exact hle hsub
    have hC0 : MvPolynomial.C (MvPolynomial.eval (0 : Fin 3 → ℚ) q) = (0 : S) := by
      rw [map_sub, hq0, zero_sub, neg_eq_zero] at hsub_ker
      simpa [phi] using hsub_ker
    have hc0 : MvPolynomial.eval (0 : Fin 3 → ℚ) q = 0 := by
      have h := congrArg (MvPolynomial.coeff 0) hC0
      simpa [MvPolynomial.coeff_C] using h
    rw [hc0, map_zero, sub_zero] at hsub
    exact hsub

lemma f_span_eq_ker : Ideal.span (Set.range f) = RingHom.ker phi := by
  rw [← X_span_eq_ker]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact f_mem_X_span i
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · change (X 0 : R) ∈ Ideal.span (Set.range f)
      have h : (X 0 : R) = X 0 * f 2 - f 0 := by
        simp [f]
        ring
      rw [h]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩))
        (Ideal.subset_span ⟨0, rfl⟩)
    · change (X 1 : R) ∈ Ideal.span (Set.range f)
      have h : (X 1 : R) = X 1 * f 2 - f 1 := by
        simp [f]
        ring
      rw [h]
      exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨2, rfl⟩))
        (Ideal.subset_span ⟨1, rfl⟩)
    · change (X 2 : R) ∈ Ideal.span (Set.range f)
      exact Ideal.subset_span ⟨2, rfl⟩

lemma not_isRegular_f : ¬ RingTheory.Sequence.IsRegular R (List.ofFn f) := by
  intro hreg
  have hlist : List.ofFn f = [f 0, f 1, f 2] := by
    simp [List.ofFn_succ]
  rw [hlist] at hreg
  have h1 := (RingTheory.Sequence.isRegular_cons_iff R (f 0) [f 1, f 2]).mp hreg
  have h2 := (RingTheory.Sequence.isRegular_cons_iff _ (f 1) [f 2]).mp h1.2
  have hsmul := h2.1
  let Q := R ⧸ (f 0 • (⊤ : Submodule R R))
  let xq : Q := Submodule.Quotient.mk (X 0)
  have hmul0 : (f 1) • xq = (f 1) • (0 : Q) := by
    rw [smul_zero]
    change Submodule.Quotient.mk (f 1 * X 0) = (0 : Q)
    rw [Submodule.Quotient.mk_eq_zero]
    have heq : f 1 * X 0 = f 0 • X 1 := by
      simp [f, smul_eq_mul]
      ring
    rw [heq]
    exact Submodule.smul_mem_pointwise_smul (X 1) (f 0) (⊤ : Submodule R R) trivial
  have hx0 : xq = 0 := hsmul hmul0
  change (Submodule.Quotient.mk (X 0) : Q) = 0 at hx0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hx0
  rcases hx0 with ⟨g, -, hg⟩
  have hmul : f 0 * g = X 0 := by simpa [smul_eq_mul] using hg
  have heval := congrArg (MvPolynomial.eval (![1, 0, 1] : Fin 3 → ℚ)) hmul
  simp [f] at heval

end Mo326055Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326055.main) := by
  intro hmain
  have hreg := hmain ℚ 3 0 Mo326055Disproof.phi Mo326055Disproof.phi_surjective
    Mo326055Disproof.f Mo326055Disproof.f_mem_X_span Mo326055Disproof.f_span_eq_ker
  exact Mo326055Disproof.not_isRegular_f hreg
