import OMAStatements.S_arxiv_2207_01448
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

open OMA.S_arxiv_2207_01448

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_01448.main := by
  intro a ha k hk S hScard hCand
  rcases ha with ⟨_, _, hinj, hpos, _, hmin⟩
  by_contra hne
  push_neg at hne
  have hsub : S.image a ⊆ Finset.Ico 1 k := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hiS, rfl⟩
    rw [Finset.mem_Ico]
    have hle : a i ≤ k := hmin i k (hCand i hiS) (fun j _ => hne j)
    have hlt : a i < k := lt_of_le_of_ne hle (hne i)
    exact ⟨hpos i, hlt⟩
  have hcard1 : (S.image a).card = S.card := Finset.card_image_of_injective S hinj
  have hcard2 : (S.image a).card ≤ (Finset.Ico 1 k).card := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hcard2
  omega
