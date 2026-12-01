import OMAStatements.S_mo_211522

-- Disproof against a statement another account has sent (pull request 119747); not merged yet.
-- One generator, no relators, and the graph a single loop labelled by the generator: the cycle
-- covering the loop has label x, whose normal closure is not trivial.

open OMA.S_mo_211522

def OMA211522.loop : LGraph 1 where
  V := Unit
  E := Unit
  src := fun _ => ()
  tgt := fun _ => ()
  lab := fun _ => 0

def OMA211522.c0 : List (OMA211522.loop.E × Bool) := [((), true)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_211522.main) := by
  intro h
  have hcyc : OMA211522.loop.IsCycle OMA211522.c0 := by
    refine ⟨by simp [OMA211522.c0], List.nodup_singleton _, by simp [OMA211522.c0],
      by first | exact List.Chain.nil | exact List.IsChain.singleton _ | exact List.isChain_singleton _, rfl⟩
  have key := h 1 0 Fin.elim0 OMA211522.loop (fun i => i.elim0) {OMA211522.c0}
    (by
      intro c hc
      rw [Set.mem_singleton_iff.mp hc]
      exact hcyc)
    (by
      intro e
      exact ⟨OMA211522.c0, rfl, List.mem_singleton.mpr rfl⟩)
  have hlab : OMA211522.loop.label OMA211522.c0 = FreeGroup.of 0 := by
    simp [LGraph.label, OMA211522.loop, OMA211522.c0]
  have hmem : FreeGroup.of (0 : Fin 1) ∈
      Subgroup.normalClosure (OMA211522.loop.label '' {OMA211522.c0}) := by
    apply Subgroup.subset_normalClosure
    exact ⟨OMA211522.c0, rfl, hlab⟩
  rw [key] at hmem
  have hr : Set.range (Fin.elim0 : Fin 0 → FreeGroup (Fin 1)) = ∅ := Set.range_eq_empty _
  rw [hr, Subgroup.normalClosure_empty, Subgroup.mem_bot] at hmem
  exact FreeGroup.of_ne_one 0 hmem
