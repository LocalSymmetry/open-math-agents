import OMAStatements.S_mo_509747
import Mathlib

namespace OMA.D509747

def pchart {X Y : Type} [TopologicalSpace X] [DiscreteTopology X] [TopologicalSpace Y]
    [Unique Y] (a : X) (P : Prop) : OpenPartialHomeomorph X Y where
  toFun := fun _ => default
  invFun := fun _ => a
  source := {x | x = a ∧ P}
  target := {_y | P}
  map_source' := fun x hx => hx.2
  map_target' := fun y hy => ⟨rfl, hy⟩
  left_inv' := fun x hx => hx.1.symm
  right_inv' := fun y _ => Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := by
    by_cases h : P
    · simp [h]
    · simp [h]
  continuousOn_toFun := continuous_const.continuousOn
  continuousOn_invFun := continuous_const.continuousOn

abbrev MM (t : unitInterval) : Type := {x : ℕ // x = 0 ∨ (x = 1 ∧ (1/2 : ℝ) < (t : ℝ))}

instance (t : unitInterval) : Finite (MM t) :=
  Finite.of_injective (fun x : MM t => (⟨x.1, by rcases x.2 with h | h <;> omega⟩ : Fin 2))
    (fun x y h => Subtype.ext (by simpa using congrArg Fin.val h))

def p0 (t : unitInterval) : MM t := ⟨0, Or.inl rfl⟩

noncomputable def p1 (t : unitInterval) : MM t :=
  if h : (1/2 : ℝ) < (t : ℝ) then ⟨1, Or.inr ⟨rfl, h⟩⟩ else p0 t

noncomputable def phi (t : unitInterval) : Bool → OpenPartialHomeomorph (MM t) (Fin 0 → ℝ)
  | false => pchart (p0 t) True
  | true => pchart (p1 t) ((1/2 : ℝ) < (t : ℝ))

lemma p1_ne (t : unitInterval) (h : (1/2 : ℝ) < (t : ℝ)) : p0 t ≠ p1 t := by
  intro e
  have := congrArg Subtype.val e
  rw [p1, dif_pos h] at this
  simp [p0] at this

end OMA.D509747

open OMA.D509747 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509747.main) := by
  intro h
  have key := @h 0 MM _ _ _ _ Bool phi ?_ ?_
  · obtain ⟨e⟩ := key
    have h0 : ∀ x : MM 0, x.1 = 0 := by
      intro x
      rcases x.2 with h | h
      · exact h
      · exfalso; have := h.2; norm_num at this
    have hb : (1/2 : ℝ) < ((1 : unitInterval) : ℝ) := by norm_num
    have : e.symm ⟨0, Or.inl rfl⟩ = e.symm ⟨1, Or.inr ⟨rfl, hb⟩⟩ :=
      Subtype.ext (by rw [h0, h0])
    have := congrArg Subtype.val (e.symm.injective this)
    simp at this
  · intro t x
    rcases x.2 with hx | hx
    · refine ⟨false, ?_, trivial⟩
      exact Subtype.ext hx
    · refine ⟨true, ?_, hx.2⟩
      apply Subtype.ext
      show x.1 = (p1 t).1
      rw [p1, dif_pos hx.2]
      exact hx.1
  · intro i j
    refine ⟨?_, ?_⟩
    · cases j <;> cases i
      · convert isOpen_univ
        ext q
        simp [phi, pchart]
      · convert isOpen_empty
        ext q
        simp only [phi, pchart, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h1, h2⟩
        exact p1_ne _ h2 (by simpa using h1)
      · convert isOpen_empty
        ext q
        simp only [phi, pchart, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h2, h1, -⟩
        exact p1_ne _ h2 (by simpa using h1.symm)
      · have : IsOpen {q : (Fin 0 → ℝ) × unitInterval | (1/2 : ℝ) < ((q.2 : unitInterval) : ℝ)} :=
          isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)
        convert this using 1
        ext q
        simp [phi, pchart]
    · have : (fun q : (Fin 0 → ℝ) × unitInterval => ((phi q.2 i) ((phi q.2 j).symm q.1), q.2))
          = fun q => (default, q.2) := by
        funext q
        exact Prod.ext (Subsingleton.elim _ _) rfl
      rw [this]
      exact (continuous_const.prodMk continuous_snd).continuousOn
