import OMAStatements.S_mo_235646
import Mathlib

namespace OMA.S_mo_235646

universe u v

theorem part1 (A : Type u) (B : Type v) [Group A] [Group B] (ψ : B ≃* B) :
    ∃ φ : (A × B) ≃* (A × B), ∀ x, (φ x).2 = ψ x.2 :=
  ⟨(MulEquiv.refl A).prodCongr ψ, fun x => rfl⟩

theorem ker_iff (x : ZMod 2 × ZMod 4) : x ∈ reduceSecond.ker ↔ ∃ y, x = y + y := by
  rw [AddMonoidHom.mem_ker]
  revert x
  decide +kernel

theorem part_char : reduceSecond.ker.Characteristic := by
  rw [AddSubgroup.characteristic_iff_comap_eq]
  intro φ
  ext x
  rw [AddSubgroup.mem_comap, ker_iff, ker_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨φ.symm y, ?_⟩
    have : x = φ.symm (φ x) := (φ.symm_apply_apply x).symm
    rw [this]
    simp only [AddEquiv.coe_toAddMonoidHom] at hy
    rw [hy, map_add]
  · rintro ⟨y, rfl⟩
    exact ⟨φ y, by simp⟩

theorem aux : ∀ y : ZMod 2 × ZMod 4, reduceSecond y = (0, 1) → y + y ≠ 0 := by
  decide +kernel

theorem part3 : ¬ ∃ φ : (ZMod 2 × ZMod 4) ≃+ (ZMod 2 × ZMod 4),
        ∀ x, reduceSecond (φ x) = (reduceSecond x).swap := by
  rintro ⟨φ, hφ⟩
  have h1 := hφ (1, 0)
  have h2 : reduceSecond (1, 0) = (1, 0) := by decide +kernel
  rw [h2] at h1
  apply aux (φ (1, 0)) h1
  rw [← map_add]
  have : ((1, 0) : ZMod 2 × ZMod 4) + (1, 0) = 0 := by decide
  rw [this, map_zero]

theorem surj : Function.Surjective reduceSecond := by
  intro y
  revert y
  decide +kernel

end OMA.S_mo_235646

theorem OMA.solution : type_of% @OMA.S_mo_235646.main := by
  exact ⟨fun A B _ _ ψ => OMA.S_mo_235646.part1 A B ψ,
    OMA.S_mo_235646.surj, OMA.S_mo_235646.part_char, OMA.S_mo_235646.part3⟩
