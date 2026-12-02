import OMAStatements.S_mo_158415
import Mathlib

namespace OMA.S_mo_158415

open scoped BigOperators RealInnerProductSpace

theorem key {W ι : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [Fintype ι]
    (T : ι → Module.End ℝ W) (hT : ∀ i (u v : W), ⟪T i u, v⟫ = -⟪T i v, u⟫) :
    (∑ i, (T i).comp (T i)).IsSymmetric ∧
      (∀ w : W, ⟪(∑ i, (T i).comp (T i)) w, w⟫ = -∑ i, ‖T i w‖ ^ 2) := by
  have hT' : ∀ i (u v : W), ⟪T i u, v⟫ = -⟪u, T i v⟫ := by
    intro i u v; rw [hT, real_inner_comm]
  refine ⟨?_, ?_⟩
  · intro u v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT', hT', neg_neg]
  · intro w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, sum_inner]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hT', real_inner_self_eq_norm_sq]

end OMA.S_mo_158415

open scoped BigOperators RealInnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_158415.main := by
  intro L W ι _ _ _ _ _ _ _ B _ _ b ρ hρ
  intro H
  obtain ⟨hsym, hkey⟩ := OMA.S_mo_158415.key (fun i => ρ (b i)) (fun i u v => hρ (b i) u v)
  refine ⟨hsym, ?_, ?_⟩
  · intro μ w hw hμ
    have h1 := hkey w
    have hH : H w = μ • w := hμ
    change ⟪H w, w⟫ = _ at h1
    rw [hH, real_inner_smul_left, real_inner_self_eq_norm_sq] at h1
    have hpos : 0 < ‖w‖ ^ 2 := by positivity
    have hnn : 0 ≤ ∑ i, ‖ρ (b i) w‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨?_, ?_⟩
    · field_simp
      linarith
    · nlinarith
  · intro w
    constructor
    · intro h0
      have h1 := hkey w
      change ⟪H w, w⟫ = _ at h1
      rw [h0, inner_zero_left] at h1
      have hs : ∑ i, ‖ρ (b i) w‖ ^ 2 = 0 := by linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)] at hs
      have hi : ∀ i, ρ (b i) w = 0 := fun i => by
        have := hs i (Finset.mem_univ i)
        simpa using this
      intro x
      rw [← b.sum_repr x, map_sum]
      simp [hi]
    · intro h
      change (∑ i, (ρ (b i)).comp (ρ (b i))) w = 0
      simp [h]
