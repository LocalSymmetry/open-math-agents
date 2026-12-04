import OMAStatements.S_mo_124959
import Mathlib

-- Problem: Smallest class of rings closed under familiar operations
-- Upstream: formal-conjectures statements/mo-124959.lean:0 (declaration OMA.S_mo_124959.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Polynomial

namespace OMAAux124959

open OMA.S_mo_124959

lemma map_eq (r : pullback) :
    Polynomial.map (Int.castRingHom (ZMod 2)) r.1.1 = Polynomial.C r.1.2 := r.2

lemma even_coeff (r : pullback) (n : ℕ) (hn : n ≠ 0) : (2:ℤ) ∣ r.1.1.coeff n := by
  have h := congrArg (fun p => Polynomial.coeff p n) (map_eq r)
  simp only [Polynomial.coeff_map, Polynomial.coeff_C, hn, if_false] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using h)

lemma even_coeff0 (r : pullback) (h0 : r.1.2 = 0) (n : ℕ) : (2:ℤ) ∣ r.1.1.coeff n := by
  have h := congrArg (fun p => Polynomial.coeff p n) (map_eq r)
  simp only [Polynomial.coeff_map, h0, map_zero, Polynomial.coeff_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa using h)

end OMAAux124959

open OMAAux124959 in
theorem OMA.solution : type_of% @OMA.S_mo_124959.main := by
  intro hN
  let f : OMA.S_mo_124959.pullback →+* ZMod 2 :=
    (RingHom.snd _ _).comp OMA.S_mo_124959.pullback.subtype
  let I : Ideal OMA.S_mo_124959.pullback := RingHom.ker f
  have hI : ∀ m, m ∈ I ↔ m.1.2 = 0 := fun m => by
    simp [I, f, RingHom.mem_ker]
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian I : I.FG)
  let D : ℕ := S.sup (fun s => s.1.1.natDegree) + 1
  let Q : OMA.S_mo_124959.pullback → Prop := fun m =>
    m.1.2 = 0 ∧ ∀ n, D ≤ n → (4:ℤ) ∣ m.1.1.coeff n
  have key : ∀ m ∈ Ideal.span (S : Set OMA.S_mo_124959.pullback), Q m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem s hs =>
      have hsI : s ∈ I := hS ▸ Ideal.subset_span hs
      refine ⟨(hI s).mp hsI, fun n hn => ?_⟩
      have hdeg : s.1.1.natDegree < n := by
        have : s.1.1.natDegree ≤ S.sup (fun s => s.1.1.natDegree) :=
          Finset.le_sup (f := fun s : OMA.S_mo_124959.pullback => s.1.1.natDegree) hs
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
      exact dvd_zero _
    | zero => exact ⟨rfl, fun n _ => by simp⟩
    | add x y _ _ hx hy =>
      refine ⟨?_, fun n hn => ?_⟩
      · show x.1.2 + y.1.2 = 0
        rw [hx.1, hy.1, add_zero]
      · show (4:ℤ) ∣ (x.1.1 + y.1.1).coeff n
        rw [Polynomial.coeff_add]
        exact dvd_add (hx.2 n hn) (hy.2 n hn)
    | smul r x _ hx =>
      refine ⟨?_, fun n hn => ?_⟩
      · show r.1.2 * x.1.2 = 0
        rw [hx.1, mul_zero]
      · show (4:ℤ) ∣ (r.1.1 * x.1.1).coeff n
        rw [Polynomial.coeff_mul]
        apply Finset.dvd_sum
        intro ij hij
        have hij : ij.1 + ij.2 = n := by simpa using hij
        by_cases hi : ij.1 = 0
        · have : ij.2 = n := by omega
          rw [this]
          exact dvd_mul_of_dvd_right (hx.2 n hn) _
        · have h4 : (4:ℤ) = 2 * 2 := by norm_num
          rw [h4]
          exact mul_dvd_mul (even_coeff r ij.1 hi) (even_coeff0 x hx.1 ij.2)
  have hmem : ((2 : ℤ[X]) * X ^ D, (0 : ZMod 2)) ∈ OMA.S_mo_124959.pullback := by
    show Polynomial.map (Int.castRingHom (ZMod 2)) ((2 : ℤ[X]) * X ^ D) = Polynomial.C 0
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_zero]
    have : Polynomial.map (Int.castRingHom (ZMod 2)) (2 : ℤ[X]) = 0 := by
      rw [Polynomial.map_ofNat]
      exact CharTwo.two_eq_zero
    rw [this, zero_mul]
  let m0 : OMA.S_mo_124959.pullback := ⟨_, hmem⟩
  have hm0 : m0 ∈ I := (hI m0).mpr rfl
  rw [← hS] at hm0
  have hQ := (key m0 hm0).2 D le_rfl
  have hc : m0.1.1.coeff D = 2 := by
    show ((2 : ℤ[X]) * X ^ D).coeff D = 2
    rw [Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow_self, mul_one]
  rw [hc] at hQ
  norm_num at hQ
