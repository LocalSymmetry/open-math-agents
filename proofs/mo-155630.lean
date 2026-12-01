import OMAStatements.S_mo_155630

-- Proof of MathOverflow 155630 against waiting PR 120111 (mod 9 = 6, verified faithful).
-- Part 1: For G = cycleGraph (n + 3), edges are e i = s(i, i + 1) (card = n + 3).
--   G is 2-vertex-connected (deleting v leaves the path v+1 -> v+2 -> ... -> v+n+2).
--   Deleting any two distinct cycle edges e i, e j disconnects i from i + 1 across the cut
--   A = {x | (x - (i + 1)).val <= (j - (i + 1)).val}. Hence good = {E \ {e i}} when |B| = 1
--   and good = empty otherwise.
-- Part 2: Every S = W union A with A subseteq E \ (B union W) belongs to good E B,
--   giving |good E B| >= 2^(|E| - |B| - |W|) and probability >= 1 / 2^(|B| + |W|).

open SimpleGraph Finset

namespace Mo155630Proof

open OMA.S_mo_155630

def cycEdge (n : ℕ) (i : Fin (n + 3)) : Sym2 (Fin (n + 3)) := s(i, i + 1)

lemma fin_one_val (n : ℕ) : (1 : Fin (n + 3)).val = 1 := by
  change 1 % (n + 3) = 1
  exact Nat.mod_eq_of_lt (by omega)

lemma fin_two_val (n : ℕ) : (2 : Fin (n + 3)).val = 2 := by
  change 2 % (n + 3) = 2
  exact Nat.mod_eq_of_lt (by omega)

lemma fin_neg_one_val (n : ℕ) : (-1 : Fin (n + 3)).val = n + 2 := by
  have h : (⟨n + 2, by omega⟩ : Fin (n + 3)) + 1 = 0 := by
    ext
    change (n + 2 + (1 : Fin (n + 3)).val) % (n + 3) = 0
    rw [fin_one_val n]
    have hadd : n + 2 + 1 = n + 3 := by omega
    rw [hadd, Nat.mod_self]
  have h' : (-1 : Fin (n + 3)) = ⟨n + 2, by omega⟩ := (eq_neg_of_add_eq_zero_left h).symm
  rw [h']

lemma fin_add_one_ne_self {n : ℕ} (i : Fin (n + 3)) : i + 1 ≠ i := by
  intro h
  have h1 : (i + 1) - i = i - i := congrArg (· - i) h
  rw [add_sub_cancel_left, sub_self] at h1
  have hval : ((1 : Fin (n + 3)).val) = 0 := congrArg Fin.val h1
  rw [fin_one_val n] at hval
  omega

lemma cycEdge_inj (n : ℕ) : Function.Injective (cycEdge n) := by
  intro i j hij
  dsimp [cycEdge] at hij
  rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have hsum : (2 : Fin (n + 3)) = 0 := by
      have hi : i + 2 = i := by
        calc i + 2 = i + (1 + 1) := rfl
          _ = (i + 1) + 1 := (add_assoc i 1 1).symm
          _ = j + 1 := by rw [h2]
          _ = i := h1.symm
      have := congrArg (· - i) hi
      simpa using this
    have hval : (2 : Fin (n + 3)).val = 0 := congrArg Fin.val hsum
    rw [fin_two_val n] at hval
    omega

lemma cyc_adj_iff {n : ℕ} (u v : Fin (n + 3)) :
    (cycleGraph (n + 3)).Adj u v ↔ v = u + 1 ∨ u = v + 1 := by
  rw [cycleGraph_adj]
  constructor
  · rintro (h | h)
    · right; exact (eq_add_of_sub_eq h).trans (add_comm 1 v)
    · left; exact (eq_add_of_sub_eq h).trans (add_comm 1 u)
  · rintro (rfl | rfl)
    · right; simp
    · left; simp

lemma cyc_edgeFinset_eq (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset = Finset.univ.image (cycEdge n) := by
  ext e
  simp only [mem_edgeFinset, mem_image, mem_univ, true_and]
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, cyc_adj_iff]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨u, rfl⟩
      · exact ⟨v, by dsimp [cycEdge]; exact Sym2.eq_swap⟩
    · rintro ⟨i, hi⟩
      dsimp [cycEdge] at hi
      rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl

lemma cyc_edgeFinset_card (n : ℕ) : (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  rw [cyc_edgeFinset_eq, Finset.card_image_of_injective _ (cycEdge_inj n), Finset.card_fin]

lemma cyc_reachable_from_zero (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n + 3), (cycleGraph (n + 3)).Reachable 0 ⟨k, hk⟩ := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Reachable.refl _
  | succ k ih =>
    intro hk
    have hk' : k < n + 3 := by omega
    have hprev := ih hk'
    have hadj : (cycleGraph (n + 3)).Adj ⟨k, hk'⟩ ⟨k + 1, hk⟩ := by
      rw [cyc_adj_iff]
      left
      ext
      change k + 1 = (k + (1 : Fin (n + 3)).val) % (n + 3)
      rw [fin_one_val n, Nat.mod_eq_of_lt (by omega)]
    exact hprev.trans hadj.reachable

lemma cyc_twoConn (n : ℕ) : TwoConn (cycleGraph (n + 3)) := by
  constructor
  · refine Connected.mk fun u v => ?_
    exact (cyc_reachable_from_zero n u.val u.isLt).symm.trans
      (cyc_reachable_from_zero n v.val v.isLt)
  · intro v
    have : Nonempty ({v}ᶜ : Set (Fin (n + 3))) :=
      ⟨⟨v + 1, Set.mem_compl_singleton_iff.mpr (fin_add_one_ne_self v)⟩⟩
    have hstep : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < n + 3)
        (hmem : v + ⟨k, hk⟩ ∈ ({v}ᶜ : Set (Fin (n + 3)))),
          ((cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable
            ⟨v + 1, Set.mem_compl_singleton_iff.mpr (fin_add_one_ne_self v)⟩
            ⟨v + ⟨k, hk⟩, hmem⟩ := by
      intro k
      induction k with
      | zero => intro hk1; omega
      | succ k ih =>
        intro _ hk hmem
        by_cases hk0 : k = 0
        · subst hk0
          have h1eq : (⟨1, hk⟩ : Fin (n + 3)) = 1 := by
            ext; exact (fin_one_val n).symm
          convert Reachable.refl _ using 1
          exact Subtype.ext (by simp [h1eq])
        · have hk1' : 1 ≤ k := by omega
          have hklt' : k < n + 3 := by omega
          have hmem' : v + ⟨k, hklt'⟩ ∈ ({v}ᶜ : Set (Fin (n + 3))) := by
            rw [Set.mem_compl_singleton_iff]
            intro heq
            have h0 : (⟨k, hklt'⟩ : Fin (n + 3)) = 0 := by
              have := congrArg (· - v) heq
              simpa using this
            have hval : k = 0 := congrArg Fin.val h0
            omega
          have hprev := ih hk1' hklt' hmem'
          have hadj : ((cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Adj
              ⟨v + ⟨k, hklt'⟩, hmem'⟩ ⟨v + ⟨k + 1, hk⟩, hmem⟩ := by
            show (cycleGraph (n + 3)).Adj (v + ⟨k, hklt'⟩) (v + ⟨k + 1, hk⟩)
            rw [cyc_adj_iff]
            left
            have hsucc : (⟨k + 1, hk⟩ : Fin (n + 3)) = ⟨k, hklt'⟩ + 1 := by
              ext
              change k + 1 = (k + (1 : Fin (n + 3)).val) % (n + 3)
              rw [fin_one_val n, Nat.mod_eq_of_lt (by omega)]
            rw [hsucc]; abel
          exact hprev.trans hadj.reachable
    refine Connected.mk fun x y => ?_
    have hfrom1 : ∀ z : ({v}ᶜ : Set (Fin (n + 3))),
        ((cycleGraph (n + 3)).induce ({v}ᶜ : Set (Fin (n + 3)))).Reachable
          ⟨v + 1, Set.mem_compl_singleton_iff.mpr (fin_add_one_ne_self v)⟩ z := by
      intro z
      have hne : z.val ≠ v := Set.mem_compl_singleton_iff.mp z.2
      have hdv : 1 ≤ (z.val - v).val := by
        by_contra h0
        have hv0 : (z.val - v).val = 0 := by omega
        have heq0 : z.val - v = 0 := Fin.ext hv0
        exact hne (sub_eq_zero.mp heq0)
      have hz_eq : v + ⟨(z.val - v).val, (z.val - v).isLt⟩ = z.val := by
        change v + (z.val - v) = z.val
        abel
      have hreach := hstep (z.val - v).val hdv (z.val - v).isLt (by rw [hz_eq]; exact z.2)
      convert hreach using 1
      exact Subtype.ext hz_eq.symm
    exact (hfrom1 x).symm.trans (hfrom1 y)

lemma cyc_not_reachable_missing_two {n : ℕ} {S : Finset (Sym2 (Fin (n + 3)))}
    (hS : S ⊆ (cycleGraph (n + 3)).edgeFinset)
    {i j : Fin (n + 3)} (hij : i ≠ j)
    (hi : cycEdge n i ∉ S) (hj : cycEdge n j ∉ S) :
    ¬ (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable i (i + 1) := by
  let A : Set (Fin (n + 3)) := {x | (x - (i + 1)).val ≤ (j - (i + 1)).val}
  have hinv : ∀ u v : Fin (n + 3),
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Adj u v → (u ∈ A ↔ v ∈ A) := by
    intro u v hadj
    have hmemS : s(u, v) ∈ S := by
      rw [fromEdgeSet_adj] at hadj
      exact hadj.1
    have hmemG : s(u, v) ∈ (cycleGraph (n + 3)).edgeFinset := hS hmemS
    rw [cyc_edgeFinset_eq, Finset.mem_image] at hmemG
    obtain ⟨k, _, hk⟩ := hmemG
    have hki : k ≠ i := fun h => hi (h ▸ hk ▸ hmemS)
    have hkj : k ≠ j := fun h => hj (h ▸ hk ▸ hmemS)
    have hk_iff : k ∈ A ↔ k + 1 ∈ A := by
      simp only [A, Set.mem_setOf_eq]
      have hlast : (k - (i + 1)).val < n + 2 := by
        by_contra hge
        have hval : (k - (i + 1)).val = n + 2 := by have := (k - (i + 1)).isLt; omega
        have heq_m1 : k - (i + 1) = (-1 : Fin (n + 3)) := by
          ext
          rw [hval, fin_neg_one_val n]
        have hk_eq_i : k = i := by
          have := eq_add_of_sub_eq heq_m1
          rw [this]; abel
        exact hki hk_eq_i
      have hsucc_val : (k + 1 - (i + 1)).val = (k - (i + 1)).val + 1 := by
        have heq : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by abel
        rw [heq, Fin.val_add, fin_one_val n, Nat.mod_eq_of_lt (by omega)]
      have hne_val : (k - (i + 1)).val ≠ (j - (i + 1)).val := by
        intro hval
        have heq : k - (i + 1) = j - (i + 1) := Fin.ext hval
        exact hkj (sub_left_inj.mp heq)
      rw [hsucc_val]
      omega
    dsimp [cycEdge] at hk
    rcases Sym2.eq_iff.mp hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hk_iff
    · exact hk_iff.symm
  have hwalk_inv : ∀ {u v : Fin (n + 3)},
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Walk u v → (u ∈ A ↔ v ∈ A) := by
    intro u v w
    induction w with
    | nil => exact Iff.rfl
    | @cons a b c hab _ ih => exact (hinv a b hab).trans ih
  intro hreach
  obtain ⟨w⟩ := hreach
  have hiff := hwalk_inv w
  have hi1A : i + 1 ∈ A := by
    simp only [A, Set.mem_setOf_eq, sub_self, Fin.val_zero, Nat.zero_le]
  have hi_notA : i ∉ A := by
    simp only [A, Set.mem_setOf_eq]
    have hi_val : (i - (i + 1)).val = n + 2 := by
      have heq : i - (i + 1) = (-1 : Fin (n + 3)) := by abel
      rw [heq, fin_neg_one_val n]
    have hj_lt : (j - (i + 1)).val < n + 2 := by
      by_contra hge
      have hval : (j - (i + 1)).val = n + 2 := by have := (j - (i + 1)).isLt; omega
      have heq : j - (i + 1) = i - (i + 1) := Fin.ext (by rw [hval, hi_val])
      exact hij (sub_left_inj.mp heq).symm
    omega
  exact hi_notA (hiff.mpr hi1A)

lemma cyc_reachable_other_way (n : ℕ) (i : Fin (n + 3)) :
    (fromEdgeSet (((cycleGraph (n + 3)).edgeFinset.erase (cycEdge n i)) : Set (Sym2 (Fin (n + 3))))).Reachable
      i (i + 1) := by
  let S := (cycleGraph (n + 3)).edgeFinset.erase (cycEdge n i)
  have hstep : ∀ (k : ℕ) (hk : k ≤ n + 2),
      (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable (i + 1) (i + 1 + ⟨k, by omega⟩) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (⟨0, by omega⟩ : Fin (n + 3)) = 0 := rfl
      rw [h0, add_zero]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hsucc : (⟨k + 1, by omega⟩ : Fin (n + 3)) = ⟨k, by omega⟩ + 1 := by
        ext
        change k + 1 = (k + (1 : Fin (n + 3)).val) % (n + 3)
        rw [fin_one_val n, Nat.mod_eq_of_lt (by omega)]
      have hadj : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Adj
          (i + 1 + ⟨k, by omega⟩) (i + 1 + ⟨k + 1, by omega⟩) := by
        rw [fromEdgeSet_adj]
        refine ⟨?_, ?_⟩
        · change s(i + 1 + ⟨k, by omega⟩, i + 1 + ⟨k + 1, by omega⟩) ∈ S
          have hedge_eq : s(i + 1 + ⟨k, by omega⟩, i + 1 + ⟨k + 1, by omega⟩) =
              cycEdge n (i + 1 + ⟨k, by omega⟩) := by
            dsimp [cycEdge]
            congr 1
            rw [hsucc]; abel
          rw [hedge_eq]
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq
            have hidx : i + 1 + ⟨k, by omega⟩ = i := cycEdge_inj n heq
            have h1k : (⟨k + 1, by omega⟩ : Fin (n + 3)) = 0 := by
              have h1 := congrArg (· - i) hidx
              have h2 : i + 1 + ⟨k, by omega⟩ - i = ⟨k + 1, by omega⟩ := by
                rw [hsucc]; abel
              rw [h2, sub_self] at h1
              exact h1
            have hval : k + 1 = 0 := congrArg Fin.val h1k
            omega
          · rw [cyc_edgeFinset_eq]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        · intro heq
          rw [hsucc] at heq
          have h1 : (i + 1 + ⟨k, by omega⟩) + 1 = i + 1 + ⟨k, by omega⟩ := by
            rw [← add_assoc] at heq
            exact heq.symm
          exact fin_add_one_ne_self _ h1
      exact hprev.trans hadj.reachable
  have hfull := hstep (n + 2) le_rfl
  have hend : i + 1 + (⟨n + 2, by omega⟩ : Fin (n + 3)) = i := by
    have h0 : (1 : Fin (n + 3)) + ⟨n + 2, by omega⟩ = 0 := by
      ext
      change ((1 : Fin (n + 3)).val + (n + 2)) % (n + 3) = 0
      rw [fin_one_val n]
      have hadd : 1 + (n + 2) = n + 3 := by omega
      rw [hadd, Nat.mod_self]
    calc i + 1 + ⟨n + 2, by omega⟩
        = i + ((1 : Fin (n + 3)) + ⟨n + 2, by omega⟩) := by abel
      _ = i + 0 := by rw [h0]
      _ = i := add_zero i
  rw [hend] at hfull
  exact hfull.symm

lemma cyc_probability (n : ℕ) (B : Finset (Sym2 (Fin (n + 3))))
    (hB : B ⊆ (cycleGraph (n + 3)).edgeFinset) :
    probability (cycleGraph (n + 3)).edgeFinset B =
      if B.card = 1 then 1 / (2 : ℝ) ^ (n + 3) else 0 := by
  let G := cycleGraph (n + 3)
  let E := G.edgeFinset
  by_cases hcard1 : B.card = 1
  · rw [if_pos hcard1]
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hcard1
    have heE : e ∈ E := hB (Finset.mem_singleton_self e)
    rw [show E = (cycleGraph (n + 3)).edgeFinset from rfl, cyc_edgeFinset_eq, Finset.mem_image] at heE
    obtain ⟨i, _, rfl⟩ := heE
    have hgood_eq : good E {cycEdge n i} = {E.erase (cycEdge n i)} := by
      ext S
      simp only [good, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
      constructor
      · rintro ⟨hSE, hdisj, u, v, huv, hreach⟩
        have hnoti : cycEdge n i ∉ S := by
          intro hin
          exact Finset.disjoint_left.mp hdisj (Finset.mem_singleton_self _) hin
        have hreach_i : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable i (i + 1) := by
          dsimp [cycEdge] at huv
          rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach
          · exact hreach.symm
        ext f
        simp only [Finset.mem_erase]
        constructor
        · intro hfS
          exact ⟨fun heq => hnoti (heq ▸ hfS), hSE hfS⟩
        · rintro ⟨hfne, hfE⟩
          by_contra hfnotS
          have hfE' : f ∈ Finset.univ.image (cycEdge n) := by
            rwa [← cyc_edgeFinset_eq]
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hfE'
          have hij : i ≠ j := fun h => hfne (by rw [h])
          exact cyc_not_reachable_missing_two hSE hij hnoti hfnotS hreach_i
      · rintro rfl
        refine ⟨Finset.erase_subset _ _, ?_, i, i + 1, rfl, cyc_reachable_other_way n i⟩
        rw [Finset.disjoint_singleton_left]
        exact Finset.notMem_erase _ _
    unfold probability
    rw [hgood_eq, Finset.card_singleton, cyc_edgeFinset_card]
    simp
  · rw [if_neg hcard1]
    have hgood_empty : good E B = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      simp only [good, Finset.mem_filter, Finset.mem_powerset] at hS
      obtain ⟨hSE, hdisj, u, v, huv, hreach⟩ := hS
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨s(u, v), huv⟩
      have hge2 : 1 < B.card := by omega
      obtain ⟨e₂, he₂B, he₂ne⟩ := Finset.exists_mem_ne hge2 s(u, v)
      have he1E : s(u, v) ∈ Finset.univ.image (cycEdge n) := by
        rw [← cyc_edgeFinset_eq]; exact hB huv
      have he2E : e₂ ∈ Finset.univ.image (cycEdge n) := by
        rw [← cyc_edgeFinset_eq]; exact hB he₂B
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he1E
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he2E
      have hij : i ≠ j := fun h => he₂ne (by rw [← hi, h])
      have hnoti : cycEdge n i ∉ S := by
        intro hin; exact Finset.disjoint_left.mp hdisj (hi ▸ huv) hin
      have hnotj : cycEdge n j ∉ S := by
        intro hin; exact Finset.disjoint_left.mp hdisj he₂B hin
      have hreach_i : (fromEdgeSet (S : Set (Sym2 (Fin (n + 3))))).Reachable i (i + 1) := by
        dsimp [cycEdge] at hi
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hreach
        · exact hreach.symm
      exact cyc_not_reachable_missing_two hSE hij hnoti hnotj hreach_i
    unfold probability
    rw [hgood_empty, Finset.card_empty]
    simp

lemma structural_lower_bound (V : Type) (E B W : Finset (Sym2 V))
    (hBE : B ⊆ E) (hWE : W ⊆ E) (hBW : Disjoint B W)
    (hreach : ∃ u v : V, s(u, v) ∈ B ∧ (fromEdgeSet (W : Set (Sym2 V))).Reachable u v) :
    1 / (2 : ℝ) ^ (B.card + W.card) ≤ probability E B := by
  classical
  let R := E \ (B ∪ W)
  let T := R.powerset.image (fun A => W ∪ A)
  have hT_sub : T ⊆ good E B := by
    intro S hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hS
    rw [Finset.mem_powerset] at hA
    simp only [good, Finset.mem_filter, Finset.mem_powerset]
    have hAR : A ⊆ E \ (B ∪ W) := hA
    refine ⟨Finset.union_subset hWE (hAR.trans Finset.sdiff_subset), ?_, ?_⟩
    · rw [Finset.disjoint_union_right]
      refine ⟨hBW, Finset.disjoint_left.mpr fun e heB heA => ?_⟩
      exact (Finset.mem_sdiff.mp (hAR heA)).2 (Finset.mem_union_left W heB)
    · obtain ⟨u, v, huv, hrW⟩ := hreach
      refine ⟨u, v, huv, hrW.mono ?_⟩
      apply fromEdgeSet_mono
      intro e heW
      exact Finset.mem_coe.mpr (Finset.mem_union_left A heW)
  have hinj : Set.InjOn (fun A : Finset (Sym2 V) => W ∪ A) (R.powerset : Set (Finset (Sym2 V))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have hA₁R : A₁ ⊆ R := Finset.mem_powerset.mp hA₁
    have hA₂R : A₂ ⊆ R := Finset.mem_powerset.mp hA₂
    have hd1 : Disjoint W A₁ := Finset.disjoint_left.mpr fun e heW heA =>
      (Finset.mem_sdiff.mp (hA₁R heA)).2 (Finset.mem_union_right B heW)
    have hd2 : Disjoint W A₂ := Finset.disjoint_left.mpr fun e heW heA =>
      (Finset.mem_sdiff.mp (hA₂R heA)).2 (Finset.mem_union_right B heW)
    have h1 : (W ∪ A₁) \ W = A₁ := Finset.union_sdiff_cancel_left hd1
    have h2 : (W ∪ A₂) \ W = A₂ := Finset.union_sdiff_cancel_left hd2
    dsimp only at heq
    rw [← h1, ← h2, heq]
  have hT_card : T.card = 2 ^ R.card := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_powerset]
  have hcard_add : R.card + (B.card + W.card) = E.card := by
    have hBUW : B ∪ W ⊆ E := Finset.union_subset hBE hWE
    have hcard_u : (B ∪ W).card = B.card + W.card := Finset.card_union_of_disjoint hBW
    have hdiff := Finset.card_sdiff_add_card_eq_card hBUW
    rw [hcard_u] at hdiff
    exact hdiff
  have hgood_ge : (2 : ℝ) ^ R.card ≤ ((good E B).card : ℝ) := by
    have hle : T.card ≤ (good E B).card := Finset.card_le_card hT_sub
    rw [hT_card] at hle
    exact_mod_cast hle
  unfold probability
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ E.card := by positivity
  have hpow_pos2 : (0 : ℝ) < (2 : ℝ) ^ (B.card + W.card) := by positivity
  rw [div_le_div_iff₀ hpow_pos2 hpow_pos, one_mul]
  rw [← hcard_add, pow_add]
  exact mul_le_mul_of_nonneg_right hgood_ge hpow_pos2.le

end Mo155630Proof

theorem OMA.solution : type_of% @OMA.S_mo_155630.main :=
  ⟨fun n => ⟨Mo155630Proof.cyc_twoConn n, Mo155630Proof.cyc_probability n⟩,
   Mo155630Proof.structural_lower_bound⟩
