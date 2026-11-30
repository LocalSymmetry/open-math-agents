import OMAStatements.S_mo_334614

-- Problem: A closed set which is the closure of its interior points
-- Upstream: formal-conjectures statements/mo-334614.lean:0 (declaration OMA.S_mo_334614.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo334614

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

def V (n k : ℕ) : Set (E n) :=
  {y | ∀ i : Fin n, k ≤ (i : ℕ) → y.ofLp i = 0}

noncomputable def eSingle {n : ℕ} (i : Fin n) (a : ℝ) : E n :=
  PiLp.single 2 i a

lemma eSingle_norm {n : ℕ} (i : Fin n) (a : ℝ) : ‖eSingle i a‖ = |a| := by
  unfold eSingle
  rw [PiLp.norm_single (2 : ENNReal) (fun _ : Fin n => ℝ) i a, Real.norm_eq_abs]

lemma eSingle_apply {n : ℕ} (i j : Fin n) (a : ℝ) :
    (eSingle i a).ofLp j = if j = i then a else 0 :=
  PiLp.single_apply 2 ℝ i a j

lemma mem_closure_image_of_continuousAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {S : Set X} {x : X} (hf : ContinuousAt f x) (hx : x ∈ closure S) :
    f x ∈ closure (f '' S) := by
  rw [mem_closure_iff_nhds] at hx ⊢
  intro W hW
  obtain ⟨z, hzW, hzS⟩ := hx (f ⁻¹' W) (hf.preimage_mem_nhds hW)
  exact ⟨f z, hzW, ⟨z, hzS, rfl⟩⟩

lemma connected_disjoint_frontier {X : Type*} [TopologicalSpace X] {K W : Set X}
    (hK : IsClosed K) (hW : IsConnected W) (hdisj : Disjoint W (frontier K)) :
    W ⊆ interior K ∨ Disjoint W K := by
  have hsub : W ⊆ interior K ∪ Kᶜ := by
    intro z hz
    by_cases hzk : z ∈ K
    · left
      by_contra hni
      have hfr : z ∈ frontier K := ⟨subset_closure hzk, hni⟩
      exact Set.disjoint_left.mp hdisj hz hfr
    · exact Or.inr hzk
  have hor := hW.isPreconnected.subset_or_subset isOpen_interior hK.isOpen_compl
    (Set.disjoint_left.mpr fun z hzi hzc => hzc (interior_subset hzi)) hsub
  rcases hor with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (Set.disjoint_left.mpr fun z hzW hzK => h2 hzW hzK)

lemma mem_ball_add_eSingle {n : ℕ} {y y₀ : E n} {r δ : ℝ} (i : Fin n)
    (hdist : dist y y₀ + |δ| < r) :
    y + eSingle i δ ∈ Metric.ball y₀ r := by
  rw [Metric.mem_ball]
  have h1 : dist (y + eSingle i δ) y₀ ≤ dist (y + eSingle i δ) y + dist y y₀ :=
    dist_triangle (y + eSingle i δ) y y₀
  have h2 : dist (y + eSingle i δ) y = |δ| := by
    rw [dist_eq_norm, add_sub_cancel_left, eSingle_norm]
  linarith

lemma joinedIn_segment {n k : ℕ} {y₀ u v : E n} {r : ℝ}
    (hu : u ∈ Metric.ball y₀ r) (hv : v ∈ Metric.ball y₀ r)
    (hseg : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) • u + t • v ∉ V n k) :
    JoinedIn (Metric.ball y₀ r \ V n k) u v := by
  let γ : Path u v :=
    { toFun := fun t => (1 - (t : ℝ)) • u + (t : ℝ) • v
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  refine ⟨γ, fun t => ?_⟩
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  refine ⟨?_, hseg (t : ℝ) ht0 ht1⟩
  exact convex_ball y₀ r hu hv (sub_nonneg.mpr ht1) ht0 (by ring)

lemma ball_diff_V_connected {n k : ℕ} (hk : k + 2 ≤ n) {y₀ : E n}
    (hy₀ : y₀ ∈ V n k) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball y₀ r \ V n k) := by
  let i₀ : Fin n := ⟨k, by omega⟩
  let i₁ : Fin n := ⟨k + 1, by omega⟩
  have hi₀₁ : i₁ ≠ i₀ := by
    intro h
    have hv : (i₁ : ℕ) = (i₀ : ℕ) := congrArg Fin.val h
    simp [i₀, i₁] at hv
  let e₀ : E n := y₀ + eSingle i₀ (r / 2)
  let e₁ : E n := y₀ + eSingle i₁ (r / 2)
  have he₀_ball : e₀ ∈ Metric.ball y₀ r := by
    apply mem_ball_add_eSingle i₀
    rw [dist_self, zero_add, abs_of_pos (half_pos hr)]
    linarith
  have he₁_ball : e₁ ∈ Metric.ball y₀ r := by
    apply mem_ball_add_eSingle i₁
    rw [dist_self, zero_add, abs_of_pos (half_pos hr)]
    linarith
  have he₀_notV : e₀ ∉ V n k := by
    intro h
    have h0 : e₀.ofLp i₀ = 0 := h i₀ (by simp [i₀])
    have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
    have he0 : e₀.ofLp i₀ = y₀.ofLp i₀ + r / 2 := by
      change y₀.ofLp i₀ + (eSingle i₀ (r / 2)).ofLp i₀ = _
      rw [eSingle_apply, if_pos rfl]
    linarith
  have he₀_mem : e₀ ∈ Metric.ball y₀ r \ V n k := ⟨he₀_ball, he₀_notV⟩
  apply IsPathConnected.isConnected
  refine ⟨e₀, he₀_mem, fun u hu => ?_⟩
  apply JoinedIn.symm
  rcases hu with ⟨hu_ball, hu_notV⟩
  have hex : ∃ j : Fin n, k ≤ (j : ℕ) ∧ u.ofLp j ≠ 0 := by
    by_contra h
    push Not at h
    exact hu_notV h
  obtain ⟨j, hjk, huj⟩ := hex
  by_cases hji : j = i₀
  · subst hji
    have h1 : JoinedIn (Metric.ball y₀ r \ V n k) u e₁ := by
      apply joinedIn_segment hu_ball he₁_ball
      intro t _ _ hV
      by_cases ht : t = 1
      · subst ht
        have hval := hV i₁ (by simp [i₁])
        have hy1 : y₀.ofLp i₁ = 0 := hy₀ i₁ (by simp [i₁])
        have hcalc : ((1 - (1 : ℝ)) • u + (1 : ℝ) • e₁).ofLp i₁ = r / 2 := by
          change (1 - (1 : ℝ)) * u.ofLp i₁ +
            (1 : ℝ) * (y₀.ofLp i₁ + (eSingle i₁ (r / 2)).ofLp i₁) = r / 2
          rw [eSingle_apply, if_pos rfl, hy1]
          ring
        rw [hcalc] at hval
        linarith
      · have hval := hV i₀ (by simp [i₀])
        have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
        have hcalc : ((1 - t) • u + t • e₁).ofLp i₀ = (1 - t) * u.ofLp i₀ := by
          change (1 - t) * u.ofLp i₀ +
            t * (y₀.ofLp i₀ + (eSingle i₁ (r / 2)).ofLp i₀) = _
          rw [eSingle_apply, if_neg hi₀₁.symm, hy0]
          ring
        rw [hcalc] at hval
        rcases mul_eq_zero.mp hval with h1t | hu0
        · exact ht (by linarith)
        · exact huj hu0
    have h2 : JoinedIn (Metric.ball y₀ r \ V n k) e₁ e₀ := by
      apply joinedIn_segment he₁_ball he₀_ball
      intro t _ _ hV
      by_cases ht : t = 1
      · subst ht
        have hval := hV i₀ (by simp [i₀])
        have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
        have hcalc : ((1 - (1 : ℝ)) • e₁ + (1 : ℝ) • e₀).ofLp i₀ = r / 2 := by
          change (1 - (1 : ℝ)) * e₁.ofLp i₀ +
            (1 : ℝ) * (y₀.ofLp i₀ + (eSingle i₀ (r / 2)).ofLp i₀) = r / 2
          rw [eSingle_apply, if_pos rfl, hy0]
          ring
        rw [hcalc] at hval
        linarith
      · have hval := hV i₁ (by simp [i₁])
        have hy1 : y₀.ofLp i₁ = 0 := hy₀ i₁ (by simp [i₁])
        have hcalc : ((1 - t) • e₁ + t • e₀).ofLp i₁ = (1 - t) * (r / 2) := by
          change (1 - t) * (y₀.ofLp i₁ + (eSingle i₁ (r / 2)).ofLp i₁) +
            t * (y₀.ofLp i₁ + (eSingle i₀ (r / 2)).ofLp i₁) = _
          rw [eSingle_apply, if_pos rfl, eSingle_apply, if_neg hi₀₁, hy1]
          ring
        rw [hcalc] at hval
        rcases mul_eq_zero.mp hval with h1t | hr0
        · exact ht (by linarith)
        · linarith
    exact h1.trans h2
  · apply joinedIn_segment hu_ball he₀_ball
    intro t _ _ hV
    by_cases ht : t = 1
    · subst ht
      have hval := hV i₀ (by simp [i₀])
      have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
      have hcalc : ((1 - (1 : ℝ)) • u + (1 : ℝ) • e₀).ofLp i₀ = r / 2 := by
        change (1 - (1 : ℝ)) * u.ofLp i₀ +
          (1 : ℝ) * (y₀.ofLp i₀ + (eSingle i₀ (r / 2)).ofLp i₀) = r / 2
        rw [eSingle_apply, if_pos rfl, hy0]
        ring
      rw [hcalc] at hval
      linarith
    · have hval := hV j hjk
      have hyj : y₀.ofLp j = 0 := hy₀ j hjk
      have hcalc : ((1 - t) • u + t • e₀).ofLp j = (1 - t) * u.ofLp j := by
        change (1 - t) * u.ofLp j +
          t * (y₀.ofLp j + (eSingle i₀ (r / 2)).ofLp j) = _
        rw [eSingle_apply, if_neg hji, hyj]
        ring
      rw [hcalc] at hval
      rcases mul_eq_zero.mp hval with h1t | hu0
      · exact ht (by linarith)
      · exact huj hu0

lemma mem_closure_half_ball_pos {n k : ℕ} (hk : k < n) {y₀ y : E n} {r : ℝ}
    (hyB : y ∈ Metric.ball y₀ r) (hyV : y ∈ V n k) :
    y ∈ closure {z ∈ Metric.ball y₀ r | 0 < z.ofLp ⟨k, hk⟩} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let i₀ : Fin n := ⟨k, hk⟩
  have hrad : 0 < r - dist y y₀ := sub_pos.mpr (Metric.mem_ball.mp hyB)
  let δ : ℝ := min (ε / 2) ((r - dist y y₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hrad)
  let z : E n := y + eSingle i₀ δ
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · apply mem_ball_add_eSingle i₀
    rw [abs_of_pos hδ_pos]
    have hδ_le : δ ≤ (r - dist y y₀) / 2 := min_le_right _ _
    linarith
  · have hy0 : y.ofLp i₀ = 0 := hyV i₀ (by simp [i₀])
    change 0 < y.ofLp i₀ + (eSingle i₀ δ).ofLp i₀
    rw [eSingle_apply, if_pos rfl, hy0, zero_add]
    exact hδ_pos
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, eSingle_norm, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith

lemma mem_closure_half_ball_neg {n k : ℕ} (hk : k < n) {y₀ y : E n} {r : ℝ}
    (hyB : y ∈ Metric.ball y₀ r) (hyV : y ∈ V n k) :
    y ∈ closure {z ∈ Metric.ball y₀ r | z.ofLp ⟨k, hk⟩ < 0} := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  let i₀ : Fin n := ⟨k, hk⟩
  have hrad : 0 < r - dist y y₀ := sub_pos.mpr (Metric.mem_ball.mp hyB)
  let δ : ℝ := min (ε / 2) ((r - dist y y₀) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hrad)
  let z : E n := y + eSingle i₀ (-δ)
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · apply mem_ball_add_eSingle i₀
    rw [abs_neg, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ (r - dist y y₀) / 2 := min_le_right _ _
    linarith
  · have hy0 : y.ofLp i₀ = 0 := hyV i₀ (by simp [i₀])
    change y.ofLp i₀ + (eSingle i₀ (-δ)).ofLp i₀ < 0
    rw [eSingle_apply, if_pos rfl, hy0, zero_add]
    linarith
  · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, eSingle_norm, abs_neg, abs_of_pos hδ_pos]
    have hδ_le : δ ≤ ε / 2 := min_le_left _ _
    linarith

lemma half_ball_pos_connected {n k : ℕ} (hk : k < n) {y₀ : E n}
    (hy₀ : y₀ ∈ V n k) {r : ℝ} (hr : 0 < r) :
    IsConnected {z ∈ Metric.ball y₀ r | 0 < z.ofLp ⟨k, hk⟩} := by
  let i₀ : Fin n := ⟨k, hk⟩
  have hconv : Convex ℝ {z ∈ Metric.ball y₀ r | 0 < z.ofLp i₀} := by
    intro a ha b hb s t hs ht hst
    refine ⟨convex_ball y₀ r ha.1 hb.1 hs ht hst, ?_⟩
    change 0 < s * a.ofLp i₀ + t * b.ofLp i₀
    have ha0 : 0 < a.ofLp i₀ := ha.2
    have hb0 : 0 < b.ofLp i₀ := hb.2
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1
      linarith
    · nlinarith
  have hne : {z ∈ Metric.ball y₀ r | 0 < z.ofLp i₀}.Nonempty := by
    refine ⟨y₀ + eSingle i₀ (r / 2), ?_, ?_⟩
    · apply mem_ball_add_eSingle i₀
      rw [dist_self, zero_add, abs_of_pos (half_pos hr)]
      linarith
    · have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
      change 0 < y₀.ofLp i₀ + (eSingle i₀ (r / 2)).ofLp i₀
      rw [eSingle_apply, if_pos rfl, hy0, zero_add]
      exact half_pos hr
  exact (hconv.isPathConnected hne).isConnected

lemma half_ball_neg_connected {n k : ℕ} (hk : k < n) {y₀ : E n}
    (hy₀ : y₀ ∈ V n k) {r : ℝ} (hr : 0 < r) :
    IsConnected {z ∈ Metric.ball y₀ r | z.ofLp ⟨k, hk⟩ < 0} := by
  let i₀ : Fin n := ⟨k, hk⟩
  have hconv : Convex ℝ {z ∈ Metric.ball y₀ r | z.ofLp i₀ < 0} := by
    intro a ha b hb s t hs ht hst
    refine ⟨convex_ball y₀ r ha.1 hb.1 hs ht hst, ?_⟩
    change s * a.ofLp i₀ + t * b.ofLp i₀ < 0
    have ha0 : a.ofLp i₀ < 0 := ha.2
    have hb0 : b.ofLp i₀ < 0 := hb.2
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1
      linarith
    · nlinarith
  have hne : {z ∈ Metric.ball y₀ r | z.ofLp i₀ < 0}.Nonempty := by
    refine ⟨y₀ + eSingle i₀ (-(r / 2)), ?_, ?_⟩
    · apply mem_ball_add_eSingle i₀
      rw [dist_self, zero_add, abs_neg, abs_of_pos (half_pos hr)]
      linarith
    · have hy0 : y₀.ofLp i₀ = 0 := hy₀ i₀ (by simp [i₀])
      change y₀.ofLp i₀ + (eSingle i₀ (-(r / 2))).ofLp i₀ < 0
      rw [eSingle_apply, if_pos rfl, hy0, zero_add]
      linarith
  exact (hconv.isPathConnected hne).isConnected

lemma open_nbhd_in_K_of_chart {n k : ℕ} {K : Set (E n)} (hK_closed : IsClosed K)
    {x : E n} (hxA : x ∈ closure (interior K)) (hx_front : x ∈ frontier K)
    (φ : OpenPartialHomeomorph (E n) (E n)) (hx_src : x ∈ φ.source)
    (hchart : φ '' (φ.source ∩ frontier K) = φ.target ∩ V n k) :
    ∃ U : Set (E n), IsOpen U ∧ x ∈ U ∧ U ∩ K ⊆ closure (interior K) := by
  set y₀ : E n := φ x with hy₀_def
  have hy₀_tgt : y₀ ∈ φ.target := φ.map_source hx_src
  have hy₀_V : y₀ ∈ V n k := by
    have hmem : y₀ ∈ φ '' (φ.source ∩ frontier K) := ⟨x, ⟨hx_src, hx_front⟩, hy₀_def.symm⟩
    rw [hchart] at hmem
    exact hmem.2
  obtain ⟨r, hr, hB_tgt⟩ := Metric.isOpen_iff.mp φ.open_target y₀ hy₀_tgt
  let B : Set (E n) := Metric.ball y₀ r
  let U : Set (E n) := φ.source ∩ φ ⁻¹' B
  have hU_open : IsOpen U := φ.isOpen_inter_preimage Metric.isOpen_ball
  have hx_U : x ∈ U := ⟨hx_src, by show φ x ∈ Metric.ball y₀ r; rw [← hy₀_def]; exact Metric.mem_ball_self hr⟩
  have hfront_iff : ∀ z ∈ U, z ∈ frontier K ↔ φ z ∈ V n k := by
    intro z hzU
    constructor
    · intro hzf
      have hmem : φ z ∈ φ '' (φ.source ∩ frontier K) := ⟨z, ⟨hzU.1, hzf⟩, rfl⟩
      rw [hchart] at hmem
      exact hmem.2
    · intro hzV
      have hmem : φ z ∈ φ.target ∩ V n k := ⟨hB_tgt hzU.2, hzV⟩
      rw [← hchart] at hmem
      obtain ⟨z', ⟨hz'_src, hz'_f⟩, hzz'⟩ := hmem
      have heq : z' = z := φ.injOn hz'_src hzU.1 hzz'
      exact heq ▸ hz'_f
  have hsymm_disj : ∀ S : Set (E n), S ⊆ B →
      Disjoint S (V n k) → Disjoint (φ.symm '' S) (frontier K) := by
    intro S hSB hSV
    rw [Set.disjoint_left]
    rintro z ⟨y, hyS, rfl⟩ hzf
    have hy_tgt : y ∈ φ.target := hB_tgt (hSB hyS)
    have hU_mem : φ.symm y ∈ U := ⟨φ.map_target hy_tgt, by show φ (φ.symm y) ∈ B; rw [φ.right_inv hy_tgt]; exact hSB hyS⟩
    have hyV : y ∈ V n k := by
      have := (hfront_iff (φ.symm y) hU_mem).mp hzf
      rwa [φ.right_inv hy_tgt] at this
    exact Set.disjoint_left.mp hSV hyS hyV
  have hU_int : (U ∩ interior K).Nonempty :=
    mem_closure_iff.mp hxA U hU_open hx_U
  refine ⟨U, hU_open, hx_U, ?_⟩
  by_cases hkn : n ≤ k
  · exfalso
    obtain ⟨z, hzU, hzi⟩ := hU_int
    have hzV : φ z ∈ V n k := fun i hi => by omega
    have hzf : z ∈ frontier K := (hfront_iff z hzU).mpr hzV
    exact hzf.2 hzi
  · by_cases hk1 : k + 1 = n
    · have hklt : k < n := by omega
      let i₀ : Fin n := ⟨k, hklt⟩
      let Bpos : Set (E n) := {y ∈ B | 0 < y.ofLp i₀}
      let Bneg : Set (E n) := {y ∈ B | y.ofLp i₀ < 0}
      let Upos : Set (E n) := φ.symm '' Bpos
      let Uneg : Set (E n) := φ.symm '' Bneg
      have hBpos_sub : Bpos ⊆ B := fun y hy => hy.1
      have hBneg_sub : Bneg ⊆ B := fun y hy => hy.1
      have hUpos_conn : IsConnected Upos :=
        (half_ball_pos_connected hklt hy₀_V hr).image φ.symm
          (φ.continuousOn_symm.mono (hBpos_sub.trans hB_tgt))
      have hUneg_conn : IsConnected Uneg :=
        (half_ball_neg_connected hklt hy₀_V hr).image φ.symm
          (φ.continuousOn_symm.mono (hBneg_sub.trans hB_tgt))
      have hUpos_disj : Disjoint Upos (frontier K) :=
        hsymm_disj Bpos hBpos_sub (Set.disjoint_left.mpr fun y hy hV =>
          ne_of_gt hy.2 (hV i₀ (by simp [i₀])))
      have hUneg_disj : Disjoint Uneg (frontier K) :=
        hsymm_disj Bneg hBneg_sub (Set.disjoint_left.mpr fun y hy hV =>
          ne_of_lt hy.2 (hV i₀ (by simp [i₀])))
      have hpos_or := connected_disjoint_frontier hK_closed hUpos_conn hUpos_disj
      have hneg_or := connected_disjoint_frontier hK_closed hUneg_conn hUneg_disj
      have hfront_in_A : U ∩ frontier K ⊆ closure (interior K) := by
        intro z ⟨hzU, hzf⟩
        have hzV : φ z ∈ V n k := (hfront_iff z hzU).mp hzf
        have hcont : ContinuousAt φ.symm (φ z) := φ.continuousAt_symm (hB_tgt hzU.2)
        have hleft : φ.symm (φ z) = z := φ.left_inv hzU.1
        rcases hpos_or with hUpos_int | hUpos_out
        · have hcl : φ z ∈ closure Bpos :=
            mem_closure_half_ball_pos hklt hzU.2 hzV
          have hzcl : z ∈ closure Upos := by
            rw [← hleft]
            exact mem_closure_image_of_continuousAt hcont hcl
          exact closure_mono hUpos_int hzcl
        · rcases hneg_or with hUneg_int | hUneg_out
          · have hcl : φ z ∈ closure Bneg :=
              mem_closure_half_ball_neg hklt hzU.2 hzV
            have hzcl : z ∈ closure Uneg := by
              rw [← hleft]
              exact mem_closure_image_of_continuousAt hcont hcl
            exact closure_mono hUneg_int hzcl
          · exfalso
            obtain ⟨w, hwU, hwi⟩ := hU_int
            have hwnf : w ∉ frontier K := fun hf => hf.2 hwi
            have hwnV : φ w ∉ V n k := fun hV => hwnf ((hfront_iff w hwU).mpr hV)
            have hw_ne : (φ w).ofLp i₀ ≠ 0 := by
              intro h0
              apply hwnV
              intro j hjk
              have hjlt : (j : ℕ) < n := j.isLt
              have hj_eq : j = i₀ := Fin.ext (by simp only [i₀]; omega)
              exact hj_eq ▸ h0
            rcases lt_or_gt_of_ne hw_ne with hlt | hgt
            · have hw_mem : w ∈ Uneg :=
                ⟨φ w, ⟨hwU.2, hlt⟩, φ.left_inv hwU.1⟩
              exact Set.disjoint_left.mp hUneg_out hw_mem (interior_subset hwi)
            · have hw_mem : w ∈ Upos :=
                ⟨φ w, ⟨hwU.2, hgt⟩, φ.left_inv hwU.1⟩
              exact Set.disjoint_left.mp hUpos_out hw_mem (interior_subset hwi)
      intro z ⟨hzU, hzK⟩
      by_cases hzi : z ∈ interior K
      · exact subset_closure hzi
      · exact hfront_in_A ⟨hzU, ⟨subset_closure hzK, hzi⟩⟩
    · have hk2 : k + 2 ≤ n := by omega
      have hklt : k < n := by omega
      let Boff : Set (E n) := B \ V n k
      let Uoff : Set (E n) := φ.symm '' Boff
      have hBoff_sub : Boff ⊆ B := Set.sdiff_subset
      have hUoff_conn : IsConnected Uoff :=
        (ball_diff_V_connected hk2 hy₀_V hr).image φ.symm
          (φ.continuousOn_symm.mono (hBoff_sub.trans hB_tgt))
      have hUoff_disj : Disjoint Uoff (frontier K) :=
        hsymm_disj Boff hBoff_sub Set.disjoint_sdiff_left
      have hoff_or := connected_disjoint_frontier hK_closed hUoff_conn hUoff_disj
      have hUoff_int : Uoff ⊆ interior K := by
        rcases hoff_or with h1 | h2
        · exact h1
        · exfalso
          obtain ⟨w, hwU, hwi⟩ := hU_int
          have hwnf : w ∉ frontier K := fun hf => hf.2 hwi
          have hwnV : φ w ∉ V n k := fun hV => hwnf ((hfront_iff w hwU).mpr hV)
          have hw_mem : w ∈ Uoff := ⟨φ w, ⟨hwU.2, hwnV⟩, φ.left_inv hwU.1⟩
          exact Set.disjoint_left.mp h2 hw_mem (interior_subset hwi)
      intro z ⟨hzU, hzK⟩
      by_cases hzi : z ∈ interior K
      · exact subset_closure hzi
      · have hzf : z ∈ frontier K := ⟨subset_closure hzK, hzi⟩
        have hzV : φ z ∈ V n k := (hfront_iff z hzU).mp hzf
        have hcl_pos : φ z ∈ closure {y ∈ B | 0 < y.ofLp ⟨k, hklt⟩} :=
          mem_closure_half_ball_pos hklt hzU.2 hzV
        have hsub_off : {y ∈ B | 0 < y.ofLp ⟨k, hklt⟩} ⊆ Boff :=
          fun y hy => ⟨hy.1, fun hV => ne_of_gt hy.2 (hV ⟨k, hklt⟩ le_rfl)⟩
        have hcl_off : φ z ∈ closure Boff := closure_mono hsub_off hcl_pos
        have hcont : ContinuousAt φ.symm (φ z) := φ.continuousAt_symm (hB_tgt hzU.2)
        have hzcl : z ∈ closure Uoff := by
          rw [← φ.left_inv hzU.1]
          exact mem_closure_image_of_continuousAt hcont hcl_off
        exact closure_mono hUoff_int hzcl

end OMA.Mo334614

theorem OMA.solution : type_of% @OMA.S_mo_334614.main := by
  intro n K _hn hK_closed hK_conn hK_int hsub
  set A : Set (EuclideanSpace ℝ (Fin n)) := closure (interior K)
  have hAK : A ⊆ K := by
    calc
      A = closure (interior K) := rfl
      _ ⊆ closure K := closure_mono interior_subset
      _ = K := hK_closed.closure_eq
  have hopen_in_K : ∀ x ∈ A, ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧ x ∈ U ∧ U ∩ K ⊆ A := by
    intro x hxA
    by_cases hxi : x ∈ interior K
    · exact ⟨interior K, isOpen_interior, hxi, fun z hz => subset_closure hz.1⟩
    · have hx_front : x ∈ frontier K := ⟨subset_closure (hAK hxA), hxi⟩
      obtain ⟨φ, k, hx_src, hchart⟩ := hsub x hx_front
      exact OMA.Mo334614.open_nbhd_in_K_of_chart hK_closed hxA hx_front φ hx_src hchart
  let W : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ (U : Set (EuclideanSpace ℝ (Fin n))) (_ : IsOpen U ∧ U ∩ K ⊆ A), U
  have hW_open : IsOpen W := isOpen_biUnion fun _ hU => hU.1
  have hAW : A ⊆ W := by
    intro x hxA
    obtain ⟨U, hUopen, hxU, hUKA⟩ := hopen_in_K x hxA
    exact Set.mem_biUnion (show IsOpen U ∧ U ∩ K ⊆ A from ⟨hUopen, hUKA⟩) hxU
  have hWK : W ∩ K ⊆ A := by
    rintro z ⟨hzW, hzK⟩
    rw [Set.mem_iUnion₂] at hzW
    obtain ⟨U, ⟨_, hUKA⟩, hzU⟩ := hzW
    exact hUKA ⟨hzU, hzK⟩
  have hKA : K ⊆ A := by
    intro z hzK
    by_contra hzA
    have hK_cov : K ⊆ W ∪ Aᶜ := fun w _ =>
      (Classical.em (w ∈ A)).elim (fun hw => Or.inl (hAW hw)) Or.inr
    have hKW_ne : (K ∩ W).Nonempty := by
      obtain ⟨w, hwi⟩ := hK_int
      exact ⟨w, interior_subset hwi, hAW (subset_closure hwi)⟩
    have hKAc_ne : (K ∩ Aᶜ).Nonempty := ⟨z, hzK, hzA⟩
    obtain ⟨w, hwK, hwW, hwAc⟩ :=
      hK_conn.isPreconnected W Aᶜ hW_open isClosed_closure.isOpen_compl hK_cov hKW_ne hKAc_ne
    exact hwAc (hWK ⟨hwW, hwK⟩)
  exact Set.Subset.antisymm hKA hAK
