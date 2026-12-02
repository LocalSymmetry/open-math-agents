import OMAStatements.S_mo_335721

open scoped BigOperators

namespace ProofMO335721

open OMA.S_mo_335721

abbrev V (N : ℕ) := Fin N × Fin N × Bool

def hNb {N : ℕ} : V N → Option (V N)
  | (i, j, false) => if h : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩, true) else none
  | (i, j, true) => if h : j.val + 1 < N then some (i, ⟨j.val + 1, h⟩, false) else none

def vNb {N : ℕ} (d : Fin N × Fin N → Bool) : V N → Option (V N)
  | (i, j, b) =>
    if (vSide d (i, j, b)).1 = i.val then
      if h : 0 < i.val then
        let i' : Fin N := ⟨i.val - 1, by omega⟩
        some (i', j, !(d (i', j)))
      else none
    else
      if h : i.val + 1 < N then
        let i' : Fin N := ⟨i.val + 1, h⟩
        some (i', j, d (i', j))
      else none

lemma vSide_snd {N : ℕ} (d : Fin N × Fin N → Bool) (i j : Fin N) (b : Bool) :
    (vSide d (i, j, b)).2 = j.val := by
  cases b <;> cases hd : d (i, j) <;> simp [vSide, hd]

lemma vSide_fst_iff {N : ℕ} (d : Fin N × Fin N → Bool) (i j : Fin N) (b : Bool) :
    ((vSide d (i, j, b)).1 = i.val ∧ b = d (i, j)) ∨
    ((vSide d (i, j, b)).1 = i.val + 1 ∧ b = !(d (i, j))) := by
  cases b <;> cases hd : d (i, j) <;> simp [vSide, hd]

lemma vSide_eq_imp_vNb {N : ℕ} (d : Fin N × Fin N → Bool) {s t : V N}
    (hne : s ≠ t) (hv : vSide d s = vSide d t) : vNb d s = some t := by
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  have h1 : (vSide d (i1, j1, b1)).1 = (vSide d (i2, j2, b2)).1 := congrArg Prod.fst hv
  have h2 : (vSide d (i1, j1, b1)).2 = (vSide d (i2, j2, b2)).2 := congrArg Prod.snd hv
  rw [vSide_snd, vSide_snd] at h2
  have hj : j1 = j2 := Fin.ext h2
  subst hj
  rcases vSide_fst_iff d i1 j1 b1 with ⟨hs1, hb1⟩ | ⟨hs1, hb1⟩ <;>
  rcases vSide_fst_iff d i2 j1 b2 with ⟨hs2, hb2⟩ | ⟨hs2, hb2⟩
  · exfalso; apply hne
    have hi : i1 = i2 := Fin.ext (by omega)
    subst hi
    exact Prod.ext rfl (Prod.ext rfl (hb1.trans hb2.symm))
  · have hi_pos : 0 < i1.val := by omega
    have hi_eq : (⟨i1.val - 1, by omega⟩ : Fin N) = i2 := Fin.ext (by dsimp; omega)
    unfold vNb
    dsimp only
    rw [if_pos hs1, dif_pos hi_pos]
    congr 1
    exact Prod.ext hi_eq (Prod.ext rfl (by rw [hi_eq]; exact hb2.symm))
  · have hi_lt : i1.val + 1 < N := by omega
    have hi_eq : (⟨i1.val + 1, hi_lt⟩ : Fin N) = i2 := Fin.ext (by dsimp; omega)
    unfold vNb
    dsimp only
    rw [if_neg (by omega), dif_pos hi_lt]
    congr 1
    exact Prod.ext hi_eq (Prod.ext rfl (by rw [hi_eq]; exact hb2.symm))
  · exfalso; apply hne
    have hi : i1 = i2 := Fin.ext (by omega)
    subst hi
    exact Prod.ext rfl (Prod.ext rfl (hb1.trans hb2.symm))

lemma hSide_eq_imp_hNb {N : ℕ} {s t : V N} (hne : s ≠ t) (hh : hSide s = hSide t) :
    hNb s = some t := by
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  cases b1 <;> cases b2 <;> simp only [hSide, Prod.mk.injEq] at hh
  · exfalso; exact hne (Prod.ext (Fin.ext hh.1) (Prod.ext (Fin.ext hh.2) rfl))
  · have hj : 0 < j1.val := by omega
    simp only [hNb, dif_pos hj, Option.some.injEq]
    exact Prod.ext (Fin.ext hh.1) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · have hj : j1.val + 1 < N := by omega
    simp only [hNb, dif_pos hj, Option.some.injEq]
    exact Prod.ext (Fin.ext hh.1) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
  · exfalso; exact hne (Prod.ext (Fin.ext hh.1) (Prod.ext (Fin.ext (by dsimp; omega)) rfl))

lemma hNb_eq_some {N : ℕ} {i1 j1 i2 j2 : Fin N} {b1 b2 : Bool}
    (h : hNb (i1, j1, b1) = some (i2, j2, b2)) :
    i1 = i2 ∧ ((b1 = false ∧ b2 = true ∧ j2.val + 1 = j1.val) ∨
      (b1 = true ∧ b2 = false ∧ j1.val + 1 = j2.val)) := by
  cases b1 <;> simp only [hNb] at h <;> split_ifs at h with hb
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hj, rfl⟩
    have hval := congrArg Fin.val hj; dsimp at hval
    exact ⟨rfl, Or.inl ⟨rfl, rfl, by omega⟩⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, hj, rfl⟩
    have hval := congrArg Fin.val hj; dsimp at hval
    exact ⟨rfl, Or.inr ⟨rfl, rfl, by omega⟩⟩

lemma vNb_eq_some {N : ℕ} {d : Fin N × Fin N → Bool} {i1 j1 i2 j2 : Fin N} {b1 b2 : Bool}
    (h : vNb d (i1, j1, b1) = some (i2, j2, b2)) :
    j1 = j2 ∧
    (((vSide d (i1, j1, b1)).1 = i1.val ∧ i2.val + 1 = i1.val ∧ b2 = !(d (i2, j2))) ∨
     ((vSide d (i1, j1, b1)).1 = i1.val + 1 ∧ i1.val + 1 = i2.val ∧ b2 = d (i2, j2))) := by
  unfold vNb at h
  dsimp only at h
  rcases vSide_fst_iff d i1 j1 b1 with ⟨hs1, _⟩ | ⟨hs1, _⟩
  · rw [if_pos hs1] at h
    split_ifs at h with hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hi, rfl, hb2⟩
    have hval := congrArg Fin.val hi; dsimp at hval
    refine ⟨rfl, Or.inl ⟨hs1, by omega, ?_⟩⟩
    rw [← hi]; exact hb2.symm
  · have hne : (vSide d (i1, j1, b1)).1 ≠ i1.val := by omega
    rw [if_neg hne] at h
    split_ifs at h with hb
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hi, rfl, hb2⟩
    have hval := congrArg Fin.val hi; dsimp at hval
    refine ⟨rfl, Or.inr ⟨hs1, by omega, ?_⟩⟩
    rw [← hi]; exact hb2.symm

lemma adj_iff_hNb_or_vNb {N : ℕ} (d : Fin N × Fin N → Bool) (s t : V N) :
    (regionGraph N d).Adj s t ↔ hNb s = some t ∨ vNb d s = some t := by
  constructor
  · intro hadj
    rw [regionGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj with ⟨hne, (hh | hv) | (hh | hv)⟩
    · exact Or.inl (hSide_eq_imp_hNb hne hh)
    · exact Or.inr (vSide_eq_imp_vNb d hne hv)
    · exact Or.inl (hSide_eq_imp_hNb hne hh.symm)
    · exact Or.inr (vSide_eq_imp_vNb d hne hv.symm)
  · rcases s with ⟨i1, j1, b1⟩
    rcases t with ⟨i2, j2, b2⟩
    intro h
    rw [regionGraph, SimpleGraph.fromRel_adj]
    rcases h with hh | hv
    · obtain ⟨rfl, ⟨rfl, rfl, hj⟩ | ⟨rfl, rfl, hj⟩⟩ := hNb_eq_some hh
      · refine ⟨(by intro he; cases he), Or.inl (Or.inl ?_)⟩
        simp [hSide]; omega
      · refine ⟨(by intro he; cases he), Or.inl (Or.inl ?_)⟩
        simp [hSide]; omega
    · obtain ⟨rfl, ⟨hs1, hi, hb2⟩ | ⟨hs1, hi, hb2⟩⟩ := vNb_eq_some hv
      · refine ⟨?_, Or.inl (Or.inr ?_)⟩
        · intro he
          have := congrArg (fun x : V N => x.1.val) he; dsimp at this; omega
        · apply Prod.ext
          · rw [hs1]
            rcases vSide_fst_iff d i2 j1 b2 with ⟨hs2, hb2'⟩ | ⟨hs2, hb2'⟩
            · rw [hb2] at hb2'; cases d (i2, j1) <;> simp at hb2'
            · omega
          · rw [vSide_snd, vSide_snd]
      · refine ⟨?_, Or.inl (Or.inr ?_)⟩
        · intro he
          have := congrArg (fun x : V N => x.1.val) he; dsimp at this; omega
        · apply Prod.ext
          · rw [hs1]
            rcases vSide_fst_iff d i2 j1 b2 with ⟨hs2, hb2'⟩ | ⟨hs2, hb2'⟩
            · omega
            · rw [hb2] at hb2'; cases d (i2, j1) <;> simp at hb2'
          · rw [vSide_snd, vSide_snd]

lemma hNb_ne_vNb {N : ℕ} (d : Fin N × Fin N → Bool) (s t : V N) :
    hNb s = some t → vNb d s ≠ some t := by
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  intro hh hv
  obtain ⟨hi_eq, _⟩ := hNb_eq_some hh
  obtain ⟨_, ⟨_, hi, _⟩ | ⟨_, hi, _⟩⟩ := vNb_eq_some hv
  · rw [hi_eq] at hi; omega
  · rw [hi_eq] at hi; omega

lemma adj_bipartite {N : ℕ} (d : Fin N × Fin N → Bool) {s t : V N}
    (hadj : (regionGraph N d).Adj s t) :
    (s.1.val + s.2.1.val) % 2 ≠ (t.1.val + t.2.1.val) % 2 := by
  rw [adj_iff_hNb_or_vNb] at hadj
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  dsimp
  rcases hadj with hh | hv
  · obtain ⟨rfl, ⟨_, _, hj⟩ | ⟨_, _, hj⟩⟩ := hNb_eq_some hh <;> omega
  · obtain ⟨rfl, ⟨_, hi, _⟩ | ⟨_, hi, _⟩⟩ := vNb_eq_some hv <;> omega

lemma neighborFinset_eq {N : ℕ} (d : Fin N × Fin N → Bool)
    [DecidableRel (regionGraph N d).Adj] (s : V N) :
    (regionGraph N d).neighborFinset s = (hNb s).toFinset ∪ (vNb d s).toFinset := by
  ext t
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Option.mem_toFinset,
    Option.mem_def, adj_iff_hNb_or_vNb]

lemma degree_eq {N : ℕ} (d : Fin N × Fin N → Bool)
    [DecidableRel (regionGraph N d).Adj] (s : V N) :
    (regionGraph N d).degree s =
      (if (hNb s).isSome then 1 else 0) + (if (vNb d s).isSome then 1 else 0) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_eq]
  have hdisj : Disjoint (hNb s).toFinset (vNb d s).toFinset := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    rw [Option.mem_toFinset] at ht1 ht2
    exact hNb_ne_vNb d s t ht1 ht2
  rw [Finset.card_union_of_disjoint hdisj]
  cases h1 : hNb s <;> cases h2 : vNb d s <;> simp

lemma degree_le_two {N : ℕ} (d : Fin N × Fin N → Bool)
    [DecidableRel (regionGraph N d).Adj] (s : V N) :
    (regionGraph N d).degree s ≤ 2 := by
  rw [degree_eq]
  split_ifs <;> omega

lemma sum_two_sub_degree {N : ℕ} (hN : 0 < N) (d : Fin N × Fin N → Bool)
    [DecidableRel (regionGraph N d).Adj] :
    ∑ s : V N, (2 - (regionGraph N d).degree s) = 4 * N := by
  have hsplit : ∀ s : V N,
      2 - (regionGraph N d).degree s =
        (if (hNb s).isSome then 0 else 1) + (if (vNb d s).isSome then 0 else 1) := by
    intro s
    rw [degree_eq]
    split_ifs <;> omega
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : ∑ s : V N, (if (hNb s).isSome then 0 else 1) = 2 * N := by
    have hprod : ∑ s : V N, (if (hNb s).isSome then 0 else 1) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((if (hNb (i, j, false)).isSome then 0 else 1) +
           (if (hNb (i, j, true)).isSome then 0 else 1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fintype.sum_bool, add_comm]
    rw [hprod]
    have hinner : ∀ i : Fin N,
        ∑ j : Fin N,
          ((if (hNb (i, j, false)).isSome then 0 else 1) +
           (if (hNb (i, j, true)).isSome then 0 else 1)) = 2 := by
      intro i
      rw [Finset.sum_add_distrib]
      have ha : ∑ j : Fin N, (if (hNb (i, j, false)).isSome then 0 else 1) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp [hNb]
        · intro j _ hne
          have hj : 0 < j.val := by
            by_contra h0
            exact hne (Fin.ext (by dsimp; omega))
          simp [hNb, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hb : ∑ j : Fin N, (if (hNb (i, j, true)).isSome then 0 else 1) = 1 := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp [hNb]; omega
        · intro j _ hne
          have hj : j.val + 1 < N := by
            by_contra h0
            exact hne (Fin.ext (by dsimp; omega))
          simp [hNb, hj]
        · intro h; exact (h (Finset.mem_univ _)).elim
      omega
    simp_rw [hinner]
    simp [mul_comm]
  have h2 : ∑ s : V N, (if (vNb d s).isSome then 0 else 1) = 2 * N := by
    have hprod : ∑ s : V N, (if (vNb d s).isSome then 0 else 1) =
        ∑ i : Fin N, ∑ j : Fin N,
          ((if (vNb d (i, j, false)).isSome then 0 else 1) +
           (if (vNb d (i, j, true)).isSome then 0 else 1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Fintype.sum_bool, add_comm]
    rw [hprod]
    have hpair : ∀ (i j : Fin N),
        (if (vNb d (i, j, false)).isSome then 0 else 1) +
        (if (vNb d (i, j, true)).isSome then 0 else 1) =
          (if 0 < i.val then 0 else 1) + (if i.val + 1 < N then 0 else 1) := by
      intro i j
      cases hd : d (i, j) <;>
        simp [vNb, vSide, hd, Nat.add_eq_left] <;>
        split_ifs <;> omega
    simp_rw [hpair]
    have hswap : ∑ i : Fin N, ∑ _j : Fin N,
          ((if 0 < i.val then 0 else 1) + (if i.val + 1 < N then 0 else 1)) =
        N * ∑ i : Fin N, ((if 0 < i.val then 0 else 1) + (if i.val + 1 < N then 0 else 1)) := by
      simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    rw [hswap]
    have hsum_i : ∑ i : Fin N, ((if 0 < i.val then 0 else 1) + (if i.val + 1 < N then 0 else 1)) = 2 := by
      rw [Finset.sum_add_distrib]
      have ha : ∑ i : Fin N, (if 0 < i.val then 0 else 1) = 1 := by
        rw [Finset.sum_eq_single ⟨0, hN⟩]
        · simp
        · intro i _ hne
          have : 0 < i.val := by by_contra h0; exact hne (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hb : ∑ i : Fin N, (if i.val + 1 < N then 0 else 1) = 1 := by
        rw [Finset.sum_eq_single ⟨N - 1, by omega⟩]
        · simp; omega
        · intro i _ hne
          have : i.val + 1 < N := by by_contra h0; exact hne (Fin.ext (by dsimp; omega))
          simp [this]
        · intro h; exact (h (Finset.mem_univ _)).elim
      omega
    rw [hsum_i]
    ring
  omega

lemma card_deg_zero_le_four {N : ℕ} (hN : 0 < N) (d : Fin N × Fin N → Bool)
    [DecidableRel (regionGraph N d).Adj] :
    (Finset.univ.filter (fun s : V N => (regionGraph N d).degree s = 0)).card ≤ 4 := by
  let i0 : Fin N := ⟨0, hN⟩
  let i1 : Fin N := ⟨N - 1, by omega⟩
  let corners : Finset (V N) :=
    {(i0, i0, false), (i1, i0, false), (i0, i1, true), (i1, i1, true)}
  have hsub : Finset.univ.filter (fun s : V N => (regionGraph N d).degree s = 0) ⊆ corners := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hdeg := hs.2
    rw [degree_eq] at hdeg
    have hh : (hNb s).isSome = false := by
      cases h : (hNb s).isSome <;> simp_all
    have hv : (vNb d s).isSome = false := by
      cases h : (vNb d s).isSome <;> simp_all
    rcases s with ⟨i, j, b⟩
    have hj : (j = i0 ∧ b = false) ∨ (j = i1 ∧ b = true) := by
      cases b
      · left
        refine ⟨Fin.ext ?_, rfl⟩
        simp only [hNb] at hh
        split_ifs at hh with hpos
        · simp at hh
        · dsimp [i0]; omega
      · right
        refine ⟨Fin.ext ?_, rfl⟩
        simp only [hNb] at hh
        split_ifs at hh with hpos
        · simp at hh
        · dsimp [i1]; omega
    have hi : i = i0 ∨ i = i1 := by
      by_cases h0 : i = i0
      · exact Or.inl h0
      · by_cases h1 : i = i1
        · exact Or.inr h1
        · exfalso
          have hi0 : 0 < i.val := by
            by_contra hle
            exact h0 (Fin.ext (by dsimp [i0]; omega))
          have hi1 : i.val + 1 < N := by
            by_contra hle
            exact h1 (Fin.ext (by dsimp [i1]; omega))
          cases b <;> cases hd : d (i, j) <;>
            simp [vNb, vSide, hd, hi0, hi1, Nat.add_eq_left] at hv
    rcases hi with rfl | rfl <;> rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [corners]
  have hcard : corners.card ≤ 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
    simp
  exact (Finset.card_le_card hsub).trans hcard

lemma walk_exists_crossing {α : Type*} {G : SimpleGraph α} {T : Finset α}
    {u w : α} (p : G.Walk u w) (hu : u ∈ T) (hw : w ∉ T) :
    ∃ y ∈ T, ∃ x ∉ T, G.Adj y x ∧ G.Reachable u x := by
  induction p with
  | nil => exact (hw hu).elim
  | @cons a b c hab p' ih =>
    by_cases hb : b ∈ T
    · obtain ⟨y, hy, x, hx, hyx, hbx⟩ := ih hb hw
      exact ⟨y, hy, x, hx, hyx, (SimpleGraph.Adj.reachable hab).trans hbx⟩
    · exact ⟨a, hu, b, hb, hab, SimpleGraph.Adj.reachable hab⟩

lemma comp_two_mul_card_sub_two_le_sum_deg {α : Type*} [Fintype α] [DecidableEq α]
    {G : SimpleGraph α} [DecidableRel G.Adj] [DecidableEq G.ConnectedComponent]
    (c : G.ConnectedComponent) :
    let S := Finset.univ.filter (fun v : α => G.connectedComponentMk v = c)
    2 * S.card - 2 ≤ ∑ v ∈ S, G.degree v := by
  intro S
  have hS_ne : S.Nonempty := by
    obtain ⟨u, hu⟩ := Quot.exists_rep c
    dsimp only [S]
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
  have hS_closed : ∀ v ∈ S, G.neighborFinset v ⊆ S := by
    intro v hv w hw
    dsimp only [S] at hv ⊢
    rw [Finset.mem_filter] at hv ⊢
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hv.2]
    exact (SimpleGraph.ConnectedComponent.eq.mpr hw.symm.reachable)
  have hS_reach : ∀ u ∈ S, ∀ v ∈ S, G.Reachable u v := by
    intro u hu v hv
    dsimp only [S] at hu hv
    rw [Finset.mem_filter] at hu hv
    exact SimpleGraph.ConnectedComponent.eq.mp (hu.2.trans hv.2.symm)
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ S.card →
      ∃ T : Finset α, T ⊆ S ∧ T.card = k ∧
        2 * (k - 1) ≤ ∑ v ∈ T, (G.neighborFinset v ∩ T).card := by
    intro k hk hkle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        obtain ⟨u, hu⟩ := hS_ne
        refine ⟨{u}, Finset.singleton_subset_iff.mpr hu, Finset.card_singleton u, by simp⟩
      · obtain ⟨T, hTS, hTcard, hTsum⟩ := ih (by omega) (by omega)
        have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u, huT⟩ := hT_ne
        have hdiff_ne : (S \ T).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hemp
          have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hemp
          have := Finset.card_le_card hsub
          omega
        obtain ⟨w, hw⟩ := hdiff_ne
        rw [Finset.mem_sdiff] at hw
        have hreach : G.Reachable u w := hS_reach u (hTS huT) w hw.1
        obtain ⟨p⟩ := hreach
        obtain ⟨y, hyT, x, hxT, hyx, hux⟩ := walk_exists_crossing p huT hw.2
        have hxS : x ∈ S := hS_closed y (hTS hyT) ((SimpleGraph.mem_neighborFinset G y x).mpr hyx)
        let T' := insert x T
        refine ⟨T', Finset.insert_subset_iff.mpr ⟨hxS, hTS⟩,
          by rw [Finset.card_insert_of_notMem hxT, hTcard], ?_⟩
        rw [Finset.sum_insert hxT]
        have hx_ge : 1 ≤ (G.neighborFinset x ∩ T').card := by
          have hy_mem : y ∈ G.neighborFinset x ∩ T' :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G x y).mpr hyx.symm,
              Finset.mem_insert_of_mem hyT⟩
          exact Finset.card_pos.mpr ⟨y, hy_mem⟩
        have hT_inc : (∑ v ∈ T, (G.neighborFinset v ∩ T).card) + 1 ≤
            ∑ v ∈ T, (G.neighborFinset v ∩ T').card := by
          have hle : ∀ v ∈ T,
              (G.neighborFinset v ∩ T).card + (if v = y then 1 else 0) ≤
                (G.neighborFinset v ∩ T').card := by
            intro v _
            by_cases hvy : v = y
            · subst hvy
              have hx_mem : x ∈ G.neighborFinset v ∩ T' :=
                Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G v x).mpr hyx,
                  Finset.mem_insert_self x T⟩
              have hx_not : x ∉ G.neighborFinset v ∩ T := fun h => hxT (Finset.mem_inter.mp h).2
              have hsub' : insert x (G.neighborFinset v ∩ T) ⊆ G.neighborFinset v ∩ T' := by
                refine Finset.insert_subset_iff.mpr ⟨hx_mem, ?_⟩
                exact Finset.inter_subset_inter_left (Finset.subset_insert x T)
              have hcard := Finset.card_le_card hsub'
              rw [Finset.card_insert_of_notMem hx_not] at hcard
              simpa using hcard
            · simp only [if_neg hvy, add_zero]
              exact Finset.card_le_card (Finset.inter_subset_inter_left (Finset.subset_insert x T))
          have hsum_le := Finset.sum_le_sum hle
          rw [Finset.sum_add_distrib] at hsum_le
          have hsum_y : ∑ v ∈ T, (if v = y then 1 else 0) = 1 := by
            rw [Finset.sum_ite_eq' T y]
            simp [hyT]
          linarith
        omega
  obtain ⟨T, hTS, hTcard, hTsum⟩ := hstep S.card (Finset.card_pos.mpr hS_ne) le_rfl
  have hTeq : T = S := Finset.eq_of_subset_of_card_le hTS hTcard.ge
  rw [hTeq] at hTsum
  have hdeg_eq : ∑ v ∈ S, (G.neighborFinset v ∩ S).card = ∑ v ∈ S, G.degree v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [Finset.inter_eq_left.mpr (hS_closed v hv), SimpleGraph.card_neighborFinset_eq_degree]
  rw [hdeg_eq] at hTsum
  omega

lemma numRegions_ge_two_mul {N : ℕ} (hN : 0 < N) (d : Fin N × Fin N → Bool) :
    2 * N ≤ numRegions N d := by
  classical
  let G := regionGraph N d
  have hK : numRegions N d = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
  rw [hK]
  have hfib : ∑ c : G.ConnectedComponent,
      ∑ v ∈ Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c), (2 - G.degree v) =
      ∑ v : V N, (2 - G.degree v) := by
    simpa using Finset.sum_fiberwise_of_maps_to
      (g := G.connectedComponentMk) (s := (Finset.univ : Finset (V N)))
      (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _) (fun v => 2 - G.degree v)
  have hcomp_le : ∀ c : G.ConnectedComponent,
      ∑ v ∈ Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c), (2 - G.degree v) ≤ 2 := by
    intro c
    let S := Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)
    have hdeg_sum : 2 * S.card - 2 ≤ ∑ v ∈ S, G.degree v :=
      comp_two_mul_card_sub_two_le_sum_deg (G := G) c
    have hadd : (∑ v ∈ S, (2 - G.degree v)) + (∑ v ∈ S, G.degree v) = 2 * S.card := by
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ v ∈ S, (2 - G.degree v) + G.degree v = 2 := fun v _ => by
        have : G.degree v ≤ 2 := degree_le_two d v; omega
      rw [Finset.sum_congr rfl hpt]
      simp [mul_comm]
    have hpos : 1 ≤ S.card := by
      obtain ⟨u, hu⟩ := Quot.exists_rep c
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
    change ∑ v ∈ S, (2 - G.degree v) ≤ 2
    omega
  have hsum_le : ∑ v : V N, (2 - G.degree v) ≤ ∑ _c : G.ConnectedComponent, 2 := by
    rw [← hfib]
    exact Finset.sum_le_sum fun c _ => hcomp_le c
  rw [sum_two_sub_degree hN d] at hsum_le
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum_le
  omega

lemma numRegions_le_max {N : ℕ} (hN : 0 < N) (d : Fin N × Fin N → Bool) :
    numRegions N d ≤ ((N + 1) ^ 2 + 1) / 2 := by
  classical
  let G := regionGraph N d
  have hK : numRegions N d = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
  rw [hK]
  have hcomp_ge : ∀ c : G.ConnectedComponent,
      let S := Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)
      4 ≤ S.card + (∑ v ∈ S, (2 - G.degree v)) + (S.filter (fun v => G.degree v = 0)).card := by
    intro c S
    have hS_closed : ∀ v ∈ S, G.neighborFinset v ⊆ S := by
      intro v hv w hw
      rw [Finset.mem_filter] at hv ⊢
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨Finset.mem_univ _, hv.2 ▸ SimpleGraph.ConnectedComponent.eq.mpr hw.symm.reachable⟩
    have hpos : 1 ≤ S.card := by
      obtain ⟨u, rfl⟩ := Quot.exists_rep c
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    by_cases h4 : 4 ≤ S.card
    · omega
    · by_cases h1 : S.card = 1
      · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
        have hdeg0 : G.degree u = 0 := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro w hw
          have hwS : w ∈ S := hS_closed u (by rw [hu]; simp) hw
          rw [hu, Finset.mem_singleton] at hwS
          subst hwS
          exact G.loopless.irrefl w ((SimpleGraph.mem_neighborFinset G w w).mp hw)
        rw [hu]
        simp [Finset.filter_singleton, hdeg0]
      · by_cases h2 : S.card = 2
        · have hdeg1 : ∀ v ∈ S, G.degree v ≤ 1 := by
            intro v hv
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            have hsub : G.neighborFinset v ⊆ S.erase v := by
              intro w hw
              refine Finset.mem_erase.mpr ⟨?_, hS_closed v hv hw⟩
              intro hwe
              subst hwe
              exact G.loopless.irrefl w ((SimpleGraph.mem_neighborFinset G w w).mp hw)
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hv] at this
            omega
          have hsum2 : 2 ≤ ∑ v ∈ S, (2 - G.degree v) := by
            have h1le : ∀ v ∈ S, 1 ≤ 2 - G.degree v := fun v hv => by have := hdeg1 v hv; omega
            have := Finset.sum_le_sum h1le
            simp only [Finset.sum_const, smul_eq_mul, mul_one] at this
            omega
          omega
        · have h3 : S.card = 3 := by omega
          let A := S.filter (fun v : V N => (v.1.val + v.2.1.val) % 2 = 0)
          let B := S.filter (fun v : V N => (v.1.val + v.2.1.val) % 2 ≠ 0)
          have hAB_disj : Disjoint A B := by
            rw [Finset.disjoint_left]
            intro v hvA hvB
            exact (Finset.mem_filter.mp hvB).2 (Finset.mem_filter.mp hvA).2
          have hAB_union : A ∪ B = S := by
            ext v
            simp only [A, B, Finset.mem_union, Finset.mem_filter]
            tauto
          have hAB_card : A.card + B.card = 3 := by
            rw [← Finset.card_union_of_disjoint hAB_disj, hAB_union, h3]
          have hdegA : ∀ v ∈ A, G.degree v ≤ B.card := by
            intro v hv
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw => ?_
            have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
            have hv0 : (v.1.val + v.2.1.val) % 2 = 0 := (Finset.mem_filter.mp hv).2
            have hne := adj_bipartite d ((SimpleGraph.mem_neighborFinset G v w).mp hw)
            exact Finset.mem_filter.mpr ⟨hS_closed v hvS hw, by omega⟩
          have hdegB : ∀ v ∈ B, G.degree v ≤ A.card := by
            intro v hv
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            refine Finset.card_le_card fun w hw => ?_
            have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
            have hv1 : (v.1.val + v.2.1.val) % 2 ≠ 0 := (Finset.mem_filter.mp hv).2
            have hne := adj_bipartite d ((SimpleGraph.mem_neighborFinset G v w).mp hw)
            exact Finset.mem_filter.mpr ⟨hS_closed v hvS hw, by omega⟩
          have hsum_deg : ∑ v ∈ S, G.degree v ≤ 4 := by
            rw [← hAB_union, Finset.sum_union hAB_disj]
            have hA : ∑ v ∈ A, G.degree v ≤ A.card * B.card := by
              simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hdegA
            have hB : ∑ v ∈ B, G.degree v ≤ B.card * A.card := by
              simpa [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum hdegB
            have hprod : A.card * B.card ≤ 2 := by
              have : A.card ≤ 3 := by omega
              interval_cases hAc : A.card <;> omega
            linarith
          have hadd : (∑ v ∈ S, (2 - G.degree v)) + (∑ v ∈ S, G.degree v) = 2 * S.card := by
            rw [← Finset.sum_add_distrib]
            have hpt : ∀ v ∈ S, (2 - G.degree v) + G.degree v = 2 := fun v _ => by
              have : G.degree v ≤ 2 := degree_le_two d v; omega
            rw [Finset.sum_congr rfl hpt]
            simp [mul_comm]
          omega
  have hsum_all := Finset.sum_le_sum (s := (Finset.univ : Finset G.ConnectedComponent))
    (fun c _ => hcomp_ge c)
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib] at hsum_all
  have hfib_card : ∑ c : G.ConnectedComponent,
      (Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)).card = 2 * (N * N) := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (g := G.connectedComponentMk) (s := (Finset.univ : Finset (V N)))
      (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool] at h1
    rw [h1]
    ring
  have hfib_deg : ∑ c : G.ConnectedComponent,
      ∑ v ∈ Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c), (2 - G.degree v) =
      4 * N := by
    have h1 := Finset.sum_fiberwise_of_maps_to
      (g := G.connectedComponentMk) (s := (Finset.univ : Finset (V N)))
      (t := (Finset.univ : Finset G.ConnectedComponent))
      (fun _ _ => Finset.mem_univ _) (fun v => 2 - G.degree v)
    rw [h1, sum_two_sub_degree hN d]
  have hfib_zero : ∑ c : G.ConnectedComponent,
      ((Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)).filter
        (fun v => G.degree v = 0)).card ≤ 4 := by
    have h1 : ∑ c : G.ConnectedComponent,
        ((Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)).filter
          (fun v => G.degree v = 0)).card =
        (Finset.univ.filter (fun s : V N => G.degree s = 0)).card := by
      have h2 := Finset.sum_fiberwise_of_maps_to
        (g := G.connectedComponentMk)
        (s := Finset.univ.filter (fun s : V N => G.degree s = 0))
        (t := (Finset.univ : Finset G.ConnectedComponent))
        (fun _ _ => Finset.mem_univ _) (fun _ => (1 : ℕ))
      simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun c _ => ?_
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    rw [h1]
    exact card_deg_zero_le_four hN d
  have hbound : 4 * Fintype.card G.ConnectedComponent ≤ 2 * (N * N) + 4 * N + 4 := by
    calc 4 * Fintype.card G.ConnectedComponent
        = Fintype.card G.ConnectedComponent * 4 := mul_comm _ _
      _ ≤ (∑ c : G.ConnectedComponent,
            (Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)).card) +
          (∑ c : G.ConnectedComponent,
            ∑ v ∈ Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c), (2 - G.degree v)) +
          (∑ c : G.ConnectedComponent,
            ((Finset.univ.filter (fun s : V N => G.connectedComponentMk s = c)).filter
              (fun v => G.degree v = 0)).card) := hsum_all
      _ ≤ 2 * (N * N) + 4 * N + 4 := by
          rw [hfib_card, hfib_deg]
          omega
  have hsq : (N + 1) ^ 2 + 1 = N * N + 2 * N + 2 := by ring
  rw [hsq]
  generalize N * N = M at hbound ⊢
  omega

def phiMin {N : ℕ} (hN : 0 < N) (s : V N) : Fin (2 * N) :=
  ⟨s.1.val + N - 1 - s.2.1.val + (if s.2.2 then 0 else 1), by
    rcases s with ⟨i, j, b⟩
    cases b <;> dsimp <;> omega⟩

def baseMin {N : ℕ} (hN : 0 < N) (k : Fin (2 * N)) : V N :=
  if h : k.val < N then
    (⟨0, hN⟩, ⟨N - 1 - k.val, by omega⟩, true)
  else
    (⟨k.val - N, by omega⟩, ⟨0, hN⟩, false)

lemma phiMin_baseMin {N : ℕ} (hN : 0 < N) (k : Fin (2 * N)) :
    phiMin hN (baseMin hN k) = k := by
  apply Fin.ext
  by_cases h : k.val < N <;> simp [baseMin, phiMin, h] <;> omega

lemma phiMin_adj_eq {N : ℕ} (hN : 0 < N) {s t : V N}
    (hadj : (regionGraph N (fun _ => true)).Adj s t) :
    phiMin hN s = phiMin hN t := by
  rw [adj_iff_hNb_or_vNb] at hadj
  apply Fin.ext
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  rcases hadj with hh | hv
  · obtain ⟨rfl, ⟨rfl, rfl, hj⟩ | ⟨rfl, rfl, hj⟩⟩ := hNb_eq_some hh <;>
      simp [phiMin] <;> omega
  · obtain ⟨rfl, ⟨hs1, hi, rfl⟩ | ⟨hs1, hi, rfl⟩⟩ := vNb_eq_some hv <;>
      cases b1 <;> simp [vSide, phiMin] at hs1 ⊢ <;> omega

lemma reach_baseMin {N : ℕ} (hN : 0 < N) (s : V N) :
    (regionGraph N (fun _ => true)).Reachable s (baseMin hN (phiMin hN s)) := by
  suffices h : ∀ m : ℕ, ∀ s : V N, s.1.val + s.2.1.val = m →
      (regionGraph N (fun _ => true)).Reachable s (baseMin hN (phiMin hN s)) by
    exact h (s.1.val + s.2.1.val) s rfl
  intro m
  induction m with
  | zero =>
    intro s hm
    rcases s with ⟨i, j, b⟩
    dsimp at hm
    have hi0 : i.val = 0 := by omega
    have hj0 : j.val = 0 := by omega
    cases b
    · have heq : (i, j, false) = baseMin hN (phiMin hN (i, j, false)) := by
        unfold baseMin phiMin
        simp only [hi0, hj0, Bool.false_eq_true, ↓reduceIte]
        rw [dif_neg (by omega)]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      rw [← heq]
    · have heq : (i, j, true) = baseMin hN (phiMin hN (i, j, true)) := by
        unfold baseMin phiMin
        simp only [hi0, hj0, ↓reduceIte]
        rw [dif_pos (by omega)]
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
      rw [← heq]
  | succ m ih =>
    intro s hm
    rcases s with ⟨i, j, b⟩
    dsimp at hm
    cases b
    · by_cases hj : 0 < j.val
      · let s' : V N := (i, ⟨j.val - 1, by omega⟩, true)
        have hadj : (regionGraph N (fun _ => true)).Adj (i, j, false) s' := by
          rw [adj_iff_hNb_or_vNb]
          left
          simp [hNb, hj, s']
        have hphi : phiMin hN (i, j, false) = phiMin hN s' := phiMin_adj_eq hN hadj
        rw [hphi]
        exact hadj.reachable.trans (ih s' (by dsimp [s']; omega))
      · have hj0 : j.val = 0 := by omega
        have heq : (i, j, false) = baseMin hN (phiMin hN (i, j, false)) := by
          unfold baseMin phiMin
          simp only [hj0, Bool.false_eq_true, ↓reduceIte]
          rw [dif_neg (by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
        rw [← heq]
    · by_cases hi : 0 < i.val
      · let s' : V N := (⟨i.val - 1, by omega⟩, j, false)
        have hadj : (regionGraph N (fun _ => true)).Adj (i, j, true) s' := by
          rw [adj_iff_hNb_or_vNb]
          right
          simp [vNb, vSide, hi, s']
        have hphi : phiMin hN (i, j, true) = phiMin hN s' := phiMin_adj_eq hN hadj
        rw [hphi]
        exact hadj.reachable.trans (ih s' (by dsimp [s']; omega))
      · have hi0 : i.val = 0 := by omega
        have heq : (i, j, true) = baseMin hN (phiMin hN (i, j, true)) := by
          unfold baseMin phiMin
          simp only [hi0, ↓reduceIte]
          rw [dif_pos (by omega)]
          exact Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
        rw [← heq]

lemma numRegions_dMin {N : ℕ} (hN : 0 < N) :
    numRegions N (fun _ => true) = 2 * N := by
  classical
  let G := regionGraph N (fun _ => true)
  have hK : numRegions N (fun _ => true) = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
  rw [hK]
  let toFun : G.ConnectedComponent → Fin (2 * N) :=
    Quot.lift (phiMin hN) fun s t (hst : G.Reachable s t) => by
      obtain ⟨p⟩ := hst
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (phiMin_adj_eq hN hadj).trans ih
  let invFun : Fin (2 * N) → G.ConnectedComponent :=
    fun k => G.connectedComponentMk (baseMin hN k)
  have heq : G.ConnectedComponent ≃ Fin (2 * N) :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun c => by
        obtain ⟨s, rfl⟩ := Quot.exists_rep c
        exact SimpleGraph.ConnectedComponent.eq.mpr (reach_baseMin hN s).symm
      right_inv := fun k => phiMin_baseMin hN k }
  rw [Fintype.card_congr heq, Fintype.card_fin]

def dMax {N : ℕ} : Fin N × Fin N → Bool :=
  fun p => decide ((p.1.val + p.2.val) % 2 = 1)

abbrev EvenGrid (N : ℕ) :=
  { p : Fin (N + 1) × Fin (N + 1) // (p.1.val + p.2.val) % 2 = 0 }

def corner {N : ℕ} (s : V N) : EvenGrid N :=
  if h : (s.1.val + s.2.1.val) % 2 = 0 then
    if s.2.2 then
      ⟨(⟨s.1.val + 1, by omega⟩, ⟨s.2.1.val + 1, by omega⟩), by dsimp; omega⟩
    else
      ⟨(⟨s.1.val, by omega⟩, ⟨s.2.1.val, by omega⟩), by dsimp; omega⟩
  else
    if s.2.2 then
      ⟨(⟨s.1.val, by omega⟩, ⟨s.2.1.val + 1, by omega⟩), by dsimp; omega⟩
    else
      ⟨(⟨s.1.val + 1, by omega⟩, ⟨s.2.1.val, by omega⟩), by dsimp; omega⟩

lemma corner_adj_eq {N : ℕ} {s t : V N} (hadj : (regionGraph N dMax).Adj s t) :
    corner s = corner t := by
  rw [adj_iff_hNb_or_vNb] at hadj
  apply Subtype.ext
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  rcases hadj with hh | hv
  · obtain ⟨rfl, ⟨rfl, rfl, hj⟩ | ⟨rfl, rfl, hj⟩⟩ := hNb_eq_some hh
    · unfold corner
      by_cases hp : (i1.val + j1.val) % 2 = 0
      · rw [dif_pos hp, dif_neg (by dsimp; omega)]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
      · rw [dif_neg hp, dif_pos (by dsimp; omega)]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
    · unfold corner
      by_cases hp : (i1.val + j1.val) % 2 = 0
      · rw [dif_pos hp, dif_neg (by dsimp; omega)]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
      · rw [dif_neg hp, dif_pos (by dsimp; omega)]
        exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · obtain ⟨rfl, ⟨hs1, hi, rfl⟩ | ⟨hs1, hi, rfl⟩⟩ := vNb_eq_some hv
    · by_cases hp : (i1.val + j1.val) % 2 = 0
      · have hd1 : dMax (i1, j1) = false := by simp [dMax, hp]
        have hd2 : dMax (i2, j1) = true := by simp [dMax]; omega
        cases b1 <;> simp [vSide, hd1] at hs1
        unfold corner
        rw [dif_pos hp, dif_neg (by dsimp; omega)]
        simp [hd2]
        omega
      · have hd1 : dMax (i1, j1) = true := by simp [dMax]; omega
        have hd2 : dMax (i2, j1) = false := by simp [dMax]; omega
        cases b1 <;> simp [vSide, hd1] at hs1
        unfold corner
        rw [dif_neg hp, dif_pos (by dsimp; omega)]
        simp [hd2]
        omega
    · by_cases hp : (i1.val + j1.val) % 2 = 0
      · have hd1 : dMax (i1, j1) = false := by simp [dMax, hp]
        have hd2 : dMax (i2, j1) = true := by simp [dMax]; omega
        cases b1 <;> simp [vSide, hd1] at hs1
        unfold corner
        rw [dif_pos hp, dif_neg (by dsimp; omega)]
        simp [hd2]
        omega
      · have hd1 : dMax (i1, j1) = true := by simp [dMax]; omega
        have hd2 : dMax (i2, j1) = false := by simp [dMax]; omega
        cases b1 <;> simp [vSide, hd1] at hs1
        unfold corner
        rw [dif_neg hp, dif_pos (by dsimp; omega)]
        simp [hd2]
        omega

lemma corner_surj {N : ℕ} (hN : 0 < N) (p : EvenGrid N) :
    ∃ s : V N, corner s = p := by
  rcases p with ⟨⟨x, y⟩, hxy⟩
  dsimp at hxy
  by_cases hx : x.val < N
  · by_cases hy : y.val < N
    · refine ⟨(⟨x.val, hx⟩, ⟨y.val, hy⟩, false), Subtype.ext ?_⟩
      unfold corner
      rw [dif_pos (by dsimp; omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext rfl)
    · have hyN : y.val = N := by omega
      refine ⟨(⟨x.val, hx⟩, ⟨N - 1, by omega⟩, true), Subtype.ext ?_⟩
      unfold corner
      rw [dif_neg (by dsimp; omega)]
      exact Prod.ext (Fin.ext rfl) (Fin.ext (by dsimp; omega))
  · have hxN : x.val = N := by omega
    by_cases hy : y.val < N
    · refine ⟨(⟨N - 1, by omega⟩, ⟨y.val, hy⟩, false), Subtype.ext ?_⟩
      unfold corner
      rw [dif_neg (by dsimp; omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl)
    · have hyN : y.val = N := by omega
      refine ⟨(⟨N - 1, by omega⟩, ⟨N - 1, by omega⟩, true), Subtype.ext ?_⟩
      unfold corner
      rw [dif_pos (by dsimp; omega)]
      exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))

lemma corner_fiber_cases {N : ℕ} {s : V N} {p : EvenGrid N} (hs : corner s = p) :
    let x := p.1.1.val
    let y := p.1.2.val
    (s.1.val = x ∧ s.2.1.val = y ∧ s.2.2 = false) ∨
    (s.1.val + 1 = x ∧ s.2.1.val = y ∧ s.2.2 = false) ∨
    (s.1.val = x ∧ s.2.1.val + 1 = y ∧ s.2.2 = true) ∨
    (s.1.val + 1 = x ∧ s.2.1.val + 1 = y ∧ s.2.2 = true) := by
  intro x y
  have h1 := congrArg (fun q : EvenGrid N => q.1.1.val) hs
  have h2 := congrArg (fun q : EvenGrid N => q.1.2.val) hs
  rcases s with ⟨i, j, b⟩
  unfold corner at h1 h2
  by_cases hp : (i.val + j.val) % 2 = 0 <;> cases b <;> simp [hp] at h1 h2
  · left; exact ⟨h1, h2, rfl⟩
  · right; right; right; exact ⟨h1, h2, rfl⟩
  · right; left; exact ⟨h1, h2, rfl⟩
  · right; right; left; exact ⟨h1, h2, rfl⟩

lemma corner_fiber_reachable {N : ℕ} {s t : V N} (hst : corner s = corner t) :
    (regionGraph N dMax).Reachable s t := by
  set p := corner s
  set x := p.1.1.val
  set y := p.1.2.val
  have hx_le : x ≤ N := Nat.lt_succ_iff.mp p.1.1.isLt
  have hy_le : y ≤ N := Nat.lt_succ_iff.mp p.1.2.isLt
  have hxy : (x + y) % 2 = 0 := p.2
  have hs := corner_fiber_cases (s := s) (p := p) rfl
  have ht := corner_fiber_cases (s := t) (p := p) hst.symm
  have hNE_NW : ∀ (hx : x < N) (hx0 : 0 < x) (hy : y < N),
      (regionGraph N dMax).Adj
        (⟨x, hx⟩, ⟨y, hy⟩, false) (⟨x - 1, by omega⟩, ⟨y, hy⟩, false) := by
    intro hx hx0 hy
    rw [adj_iff_hNb_or_vNb]
    right
    have hd1 : dMax (⟨x, hx⟩, ⟨y, hy⟩) = false := by simp [dMax, hxy]
    have hd2 : dMax (⟨x - 1, by omega⟩, ⟨y, hy⟩) = true := by simp [dMax]; omega
    simp [vNb, vSide, hd1, hd2, hx0]
  have hNE_SE : ∀ (hx : x < N) (hy : y < N) (hy0 : 0 < y),
      (regionGraph N dMax).Adj
        (⟨x, hx⟩, ⟨y, hy⟩, false) (⟨x, hx⟩, ⟨y - 1, by omega⟩, true) := by
    intro hx hy hy0
    rw [adj_iff_hNb_or_vNb]
    left
    simp [hNb, hy0]
  have hNW_SW : ∀ (hx0 : 0 < x) (hy : y < N) (hy0 : 0 < y),
      (regionGraph N dMax).Adj
        (⟨x - 1, by omega⟩, ⟨y, hy⟩, false) (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) := by
    intro hx0 hy hy0
    rw [adj_iff_hNb_or_vNb]
    left
    simp [hNb, hy0]
  have hSE_SW : ∀ (hx : x < N) (hx0 : 0 < x) (hy0 : 0 < y),
      (regionGraph N dMax).Adj
        (⟨x, hx⟩, ⟨y - 1, by omega⟩, true) (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) := by
    intro hx hx0 hy0
    rw [adj_iff_hNb_or_vNb]
    right
    have hd1 : dMax (N := N) (⟨x, hx⟩, ⟨y - 1, by omega⟩) = true := by simp [dMax]; omega
    have hd2 : dMax (N := N) (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩) = false := by simp [dMax]; omega
    simp [vNb, vSide, hd1, hx0]
    exact hd2
  rcases s with ⟨i1, j1, b1⟩
  rcases t with ⟨i2, j2, b2⟩
  dsimp at hs ht
  rcases hs with ⟨hi1, hj1, rfl⟩ | ⟨hi1, hj1, rfl⟩ | ⟨hi1, hj1, rfl⟩ | ⟨hi1, hj1, rfl⟩ <;>
  rcases ht with ⟨hi2, hj2, rfl⟩ | ⟨hi2, hj2, rfl⟩ | ⟨hi2, hj2, rfl⟩ | ⟨hi2, hj2, rfl⟩
  · have : (i1, j1, false) = (i2, j2, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [this]
  · have h1 : (i1, j1, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_NW (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_SE (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_NW (by omega) (by omega) (by omega)).reachable.trans
      (hNW_SW (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_NW (by omega) (by omega) (by omega)).reachable.symm
  · have : (i1, j1, false) = (i2, j2, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [this]
  · have h1 : (i1, j1, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_NW (by omega) (by omega) (by omega)).reachable.symm.trans
      (hNE_SE (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNW_SW (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_SE (by omega) (by omega) (by omega)).reachable.symm
  · have h1 : (i1, j1, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNE_SE (by omega) (by omega) (by omega)).reachable.symm.trans
      (hNE_NW (by omega) (by omega) (by omega)).reachable
  · have : (i1, j1, true) = (i2, j2, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [this]
  · have h1 : (i1, j1, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hSE_SW (by omega) (by omega) (by omega)).reachable
  · have h1 : (i1, j1, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNW_SW (by omega) (by omega) (by omega)).reachable.symm.trans
      (hNE_NW (by omega) (by omega) (by omega)).reachable.symm
  · have h1 : (i1, j1, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, false) = (⟨x - 1, by omega⟩, ⟨y, by omega⟩, false) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hNW_SW (by omega) (by omega) (by omega)).reachable.symm
  · have h1 : (i1, j1, true) = (⟨x - 1, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    have h2 : (i2, j2, true) = (⟨x, by omega⟩, ⟨y - 1, by omega⟩, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [h1, h2]
    exact (hSE_SW (by omega) (by omega) (by omega)).reachable.symm
  · have : (i1, j1, true) = (i2, j2, true) :=
      Prod.ext (Fin.ext (by dsimp; omega)) (Prod.ext (Fin.ext (by dsimp; omega)) rfl)
    rw [this]

lemma card_evenGrid (M : ℕ) :
    ((Finset.univ : Finset (Fin M × Fin M)).filter
      (fun p => (p.1.val + p.2.val) % 2 = 0)).card = (M ^ 2 + 1) / 2 := by
  have h1 : ∀ m : ℕ,
      ((Finset.univ : Finset (Fin m)).filter (fun a => a.val % 2 = 0)).card = (m + 1) / 2 ∧
      ((Finset.univ : Finset (Fin m)).filter (fun a => a.val % 2 = 1)).card = m / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have heven : ((Finset.univ : Finset (Fin (m + 1))).filter (fun a => a.val % 2 = 0)).card =
          ((Finset.univ : Finset (Fin m)).filter (fun a => a.val % 2 = 0)).card +
            (if m % 2 = 0 then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp
      have hodd : ((Finset.univ : Finset (Fin (m + 1))).filter (fun a => a.val % 2 = 1)).card =
          ((Finset.univ : Finset (Fin m)).filter (fun a => a.val % 2 = 1)).card +
            (if m % 2 = 1 then 1 else 0) := by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
        simp
      rw [heven, hodd, ih.1, ih.2]
      split_ifs <;> omega
  have hsum : ((Finset.univ : Finset (Fin M × Fin M)).filter
      (fun p => (p.1.val + p.2.val) % 2 = 0)).card =
      ∑ x : Fin M,
        ((Finset.univ : Finset (Fin M)).filter (fun y => (x.val + y.val) % 2 = 0)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have hrow : ∀ x : Fin M,
      ((Finset.univ : Finset (Fin M)).filter (fun y => (x.val + y.val) % 2 = 0)).card =
        if x.val % 2 = 0 then (M + 1) / 2 else M / 2 := by
    intro x
    by_cases hx : x.val % 2 = 0
    · rw [if_pos hx, ← (h1 M).1]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · rw [if_neg hx, ← (h1 M).2]
      congr 1
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  simp_rw [hrow]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have hfilt0 : (Finset.univ.filter fun x : Fin M => x.val % 2 = 0).card = (M + 1) / 2 := (h1 M).1
  have hfilt1 : (Finset.univ.filter fun x : Fin M => ¬ x.val % 2 = 0).card = M / 2 := by
    rw [← (h1 M).2]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [hfilt0, hfilt1]
  have hdiv : M = 2 * (M / 2) + M % 2 := (Nat.div_add_mod M 2).symm
  set q := M / 2
  have hmod : M % 2 = 0 ∨ M % 2 = 1 := by omega
  rcases hmod with hm0 | hm1
  · have hM : M = 2 * q := by omega
    rw [hM]
    have h1' : (2 * q + 1) / 2 = q := by omega
    rw [h1']
    have hsq : (2 * q) ^ 2 + 1 = 2 * (2 * q * q) + 1 := by ring
    rw [hsq]
    have hdiv2 : (2 * (2 * q * q) + 1) / 2 = 2 * q * q := by generalize 2 * q * q = t; omega
    rw [hdiv2]
    ring
  · have hM : M = 2 * q + 1 := by omega
    rw [hM]
    have h1' : (2 * q + 1 + 1) / 2 = q + 1 := by omega
    rw [h1']
    have hsq : (2 * q + 1) ^ 2 + 1 = 2 * ((q + 1) * (q + 1) + q * q) := by ring
    rw [hsq]
    have hdiv2 : (2 * ((q + 1) * (q + 1) + q * q)) / 2 = (q + 1) * (q + 1) + q * q := by
      generalize (q + 1) * (q + 1) + q * q = t; omega
    rw [hdiv2]

lemma numRegions_dMax {N : ℕ} (hN : 0 < N) :
    numRegions N dMax = ((N + 1) ^ 2 + 1) / 2 := by
  classical
  let G := regionGraph N dMax
  have hK : numRegions N dMax = Fintype.card G.ConnectedComponent := Nat.card_eq_fintype_card
  rw [hK]
  let toFun : G.ConnectedComponent → EvenGrid N :=
    Quot.lift corner fun s t (hst : G.Reachable s t) => by
      obtain ⟨p⟩ := hst
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (corner_adj_eq hadj).trans ih
  have hbij : Function.Bijective toFun := by
    constructor
    · intro c1 c2 heq
      obtain ⟨s, rfl⟩ := Quot.exists_rep c1
      obtain ⟨t, rfl⟩ := Quot.exists_rep c2
      exact SimpleGraph.ConnectedComponent.eq.mpr (corner_fiber_reachable heq)
    · intro p
      obtain ⟨s, hs⟩ := corner_surj hN p
      exact ⟨G.connectedComponentMk s, hs⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_subtype]
  exact card_evenGrid (N + 1)

end ProofMO335721

theorem OMA.solution : type_of% @OMA.S_mo_335721.main := by
  intro N hN
  open ProofMO335721 in
  refine ⟨⟨⟨fun _ => true, numRegions_dMin hN⟩, ?_⟩, ⟨⟨dMax, numRegions_dMax hN⟩, ?_⟩⟩
  · rintro _ ⟨d, rfl⟩
    exact numRegions_ge_two_mul hN d
  · rintro _ ⟨d, rfl⟩
    exact numRegions_le_max hN d
