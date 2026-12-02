import OMAStatements.S_mo_472149
import Mathlib

theorem opus43_acyc (n : ℕ) (M : SimpleGraph (Fin n)) (hM : ∀ v, ∃! w, M.Adj v w) :
    M.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v huv
  rw [SimpleGraph.isBridge_iff]
  intro hr
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact M.loopless.irrefl u huv
  | cons h q =>
    rename_i x
    rw [SimpleGraph.deleteEdges_adj] at h
    obtain ⟨hux, hnot⟩ := h
    obtain ⟨w, _, hw⟩ := hM u
    have hx : x = v := (hw x hux).trans (hw v huv).symm
    subst hx
    exact hnot (Set.mem_singleton _)

theorem OMA.solution : type_of% @OMA.S_mo_472149.main := by
  intro n M hM π
  exact (SimpleGraph.Iso.map π M).isAcyclic_iff.mp (opus43_acyc n M hM)
