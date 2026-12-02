import OMAStatements.S_mo_234519
import Mathlib

namespace OMA.P234519

def sg : Equiv.Perm (Fin 6) := ⟨![1,2,0,4,3,5], ![2,0,1,4,3,5], by decide, by decide⟩
def tg : Equiv.Perm (Fin 6) := ⟨![2,0,3,1,5,4], ![1,3,0,2,5,4], by decide, by decide⟩

noncomputable def f0 : FreeGroup Bool →* Equiv.Perm (Fin 6) :=
  FreeGroup.lift (fun b => if b then sg else tg)

abbrev G := ↥(f0.range)

def w : Fin 6 → ℚ := ![17, -1, -19, 8, -10, 5]

set_option maxHeartbeats 1000000 in
lemma key (h : MonoidAlgebra ℚ G)
    (hh : (MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7) * h = 1) : False := by
  set ρ := Representation.ofMulAction ℚ G (Fin 6) with hρ
  set A := Representation.asAlgebraHom ρ with hA
  set φ : MonoidAlgebra ℚ (Fin 6) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ w ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap with hφ
  have hs : φ ∘ₗ (A (MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7)) = 0 := by
    apply MonoidAlgebra.lhom_ext'
    intro i
    refine LinearMap.ext fun r => ?_
    have e1 : ∀ j, (f0.rangeRestrict (FreeGroup.of true)) • j = sg j := by
      intro j; rw [Subgroup.smul_def, MonoidHom.coe_rangeRestrict, Equiv.Perm.smul_def]; simp [f0]
    have e2 : ∀ j, (f0.rangeRestrict (FreeGroup.of false)) • j = tg j := by
      intro j; rw [Subgroup.smul_def, MonoidHom.coe_rangeRestrict, Equiv.Perm.smul_def]; simp [f0]
    simp only [LinearMap.comp_apply, map_add, LinearMap.add_apply, hA,
      Representation.asAlgebraHom_single, LinearMap.smul_apply, hρ,
      Representation.ofMulAction_single, e1, e2, one_smul, map_smul, hφ,
      Finsupp.linearCombination_single, LinearMap.zero_apply, smul_eq_mul, MonoidAlgebra.lsingle_apply,
      LinearEquiv.coe_toLinearMap, MonoidAlgebra.coeffLinearEquiv_apply, MonoidAlgebra.coeff_add,
      MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, LinearMap.zero_comp, LinearMap.id_apply, Module.End.one_apply]
    fin_cases i <;> simp [sg, tg, w] <;> ring
  have h1 : A (MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7) * A h = 1 := by
    rw [← map_mul, hh, map_one]
  have h2 : φ = 0 := by
    calc φ = φ ∘ₗ (1 : Module.End ℚ (MonoidAlgebra ℚ (Fin 6))) := (LinearMap.comp_id φ).symm
      _ = (φ ∘ₗ (A (MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of true)) 5 +
        MonoidAlgebra.single (f0.rangeRestrict (FreeGroup.of false)) 6 +
        MonoidAlgebra.single 1 7))) ∘ₗ A h := by rw [← h1, Module.End.mul_eq_comp]; exact (LinearMap.comp_assoc _ _ _).symm
      _ = 0 := by rw [hs, LinearMap.zero_comp]
  have h3 := LinearMap.congr_fun h2 (MonoidAlgebra.single 5 1)
  simp [hφ, w] at h3

end OMA.P234519

theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  refine ⟨OMA.P234519.G, inferInstance, inferInstance, OMA.P234519.f0.rangeRestrict,
    MonoidHom.rangeRestrict_surjective _, ?_⟩
  rintro ⟨h, hh⟩
  exact OMA.P234519.key h hh
