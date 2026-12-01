import OMAStatements.S_mo_164083

-- Proof of MathOverflow 164083 against waiting PR 119436 (mod 9 = 6, verified faithful).
-- For any kernel F : Fin (n+1) -> Fin (n+1) -> R, upper F i t = sup_{j >= i} F j t and
-- lower F i t = inf_{j <= i} F j t satisfy lower F i t <= F i t <= upper F i t, are bounded
-- in [0, 1], monotone in t, equal to 1 at Fin.last n, and antitone in i; hence their midpoint
-- project F = (upper F + lower F) / 2 is a stochastically monotone kernel.
-- Moreover F i t - project F i t = ((F i t - upper F i t) + (F i t - lower F i t)) / 2,
-- so |F i t - project F i t| <= eps iff every upward violation F j t - F i t (i <= j) is <= 2*eps,
-- which is also necessary for any stochastically monotone G within eps of F.

namespace Mo164083Proof

open OMA.S_mo_164083

lemma lower_le_self {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    lower F i t ≤ F i t :=
  Finset.inf'_le (fun j => F j t) (Finset.mem_Iic.mpr le_rfl)

lemma self_le_upper {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) :
    F i t ≤ upper F i t :=
  Finset.le_sup' (fun j => F j t) (Finset.mem_Ici.mpr le_rfl)

lemma upper_le_of_forall {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ)
    (h : ∀ j, i ≤ j → F j t ≤ c) : upper F i t ≤ c :=
  Finset.sup'_le _ _ fun j hj => h j (Finset.mem_Ici.mp hj)

lemma le_lower_of_forall {n : ℕ} (F : Rows n) (i t : Fin (n + 1)) (c : ℝ)
    (h : ∀ j, j ≤ i → c ≤ F j t) : c ≤ lower F i t :=
  Finset.le_inf' _ _ fun j hj => h j (Finset.mem_Iic.mp hj)

lemma upper_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => upper F i t) := by
  intro i1 i2 h12
  refine upper_le_of_forall F i2 t (upper F i1 t) fun j hj => ?_
  exact Finset.le_sup' (fun k => F k t) (Finset.mem_Ici.mpr (h12.trans hj))

lemma lower_antitone {n : ℕ} (F : Rows n) (t : Fin (n + 1)) :
    Antitone (fun i => lower F i t) := by
  intro i1 i2 h12
  refine le_lower_of_forall F i1 t (lower F i2 t) fun j hj => ?_
  exact Finset.inf'_le (fun k => F k t) (Finset.mem_Iic.mpr (hj.trans h12))

lemma upper_monotone {n : ℕ} (F : Rows n) (hF : IsKernel F) (i : Fin (n + 1)) :
    Monotone (fun t => upper F i t) := by
  intro t1 t2 ht
  refine upper_le_of_forall F i t1 (upper F i t2) fun j hj => ?_
  exact (hF.2.1 j ht).trans (Finset.le_sup' (fun k => F k t2) (Finset.mem_Ici.mpr hj))

lemma lower_monotone {n : ℕ} (F : Rows n) (hF : IsKernel F) (i : Fin (n + 1)) :
    Monotone (fun t => lower F i t) := by
  intro t1 t2 ht
  refine le_lower_of_forall F i t2 (lower F i t1) fun j hj => ?_
  exact (Finset.inf'_le (fun k => F k t1) (Finset.mem_Iic.mpr hj)).trans (hF.2.1 j ht)

lemma project_isKernel {n : ℕ} (F : Rows n) (hF : IsKernel F) : IsKernel (project F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i t
    have hlow0 : 0 ≤ lower F i t := le_lower_of_forall F i t 0 fun j _ => (hF.1 j t).1
    have hlow1 : lower F i t ≤ 1 := (lower_le_self F i t).trans (hF.1 i t).2
    have hup0 : 0 ≤ upper F i t := (hF.1 i t).1.trans (self_le_upper F i t)
    have hup1 : upper F i t ≤ 1 := upper_le_of_forall F i t 1 fun j _ => (hF.1 j t).2
    unfold project
    constructor <;> linarith
  · intro i t1 t2 ht
    have hu := upper_monotone F hF i ht
    have hl := lower_monotone F hF i ht
    unfold project
    linarith
  · intro i
    have hup1 : upper F i (Fin.last n) = 1 := by
      apply le_antisymm
      · exact upper_le_of_forall F i (Fin.last n) 1 fun j _ => (hF.2.2 j).le
      · rw [← hF.2.2 i]; exact self_le_upper F i (Fin.last n)
    have hlow1 : lower F i (Fin.last n) = 1 := by
      apply le_antisymm
      · rw [← hF.2.2 i]; exact lower_le_self F i (Fin.last n)
      · exact le_lower_of_forall F i (Fin.last n) 1 fun j _ => (hF.2.2 j).ge
    unfold project
    rw [hup1, hlow1]
    norm_num

lemma project_stochMonotone {n : ℕ} (F : Rows n) : StochMonotone (project F) := by
  intro t i1 i2 h12
  have hu := upper_antitone F t h12
  have hl := lower_antitone F t h12
  unfold project
  linarith

lemma violation_of_within_monotone {n : ℕ} (F G : Rows n) {ε : ℝ}
    (hGm : StochMonotone G) (hW : Within F G ε) :
    ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε := by
  intro i j t hij
  have hi := (abs_le.mp (hW i t)).1
  have hj := (abs_le.mp (hW j t)).2
  have hG : G j t ≤ G i t := hGm t hij
  linarith

lemma within_project_of_violation {n : ℕ} (F : Rows n) {ε : ℝ}
    (hviol : ∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) :
    Within F (project F) ε := by
  intro i t
  have hup_ge : F i t ≤ upper F i t := self_le_upper F i t
  have hlow_le : lower F i t ≤ F i t := lower_le_self F i t
  have hup_le : upper F i t ≤ F i t + 2 * ε :=
    upper_le_of_forall F i t (F i t + 2 * ε) fun j hij => by linarith [hviol i j t hij]
  have hlow_ge : F i t - 2 * ε ≤ lower F i t :=
    le_lower_of_forall F i t (F i t - 2 * ε) fun j hji => by linarith [hviol j i t hji]
  rw [abs_le]
  unfold project
  constructor <;> linarith

lemma main_proof : ∀ (n : ℕ) (F : Rows n), IsKernel F →
    IsKernel (project F) ∧ StochMonotone (project F) ∧
      ∀ ε : ℝ, 0 ≤ ε →
        ((∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε) ∧
        (∀ G : Rows n, IsKernel G → StochMonotone G → Within F G ε → Within F (project F) ε) := by
  intro n F hF
  have hPmono : StochMonotone (project F) := project_stochMonotone F
  refine ⟨project_isKernel F hF, hPmono, fun ε _ => ?_⟩
  have hiff : (∀ i j t, i ≤ j → F j t - F i t ≤ 2 * ε) ↔ Within F (project F) ε :=
    ⟨within_project_of_violation F, violation_of_within_monotone F (project F) hPmono⟩
  refine ⟨hiff, fun G _ hGm hWG => ?_⟩
  exact hiff.mp (violation_of_within_monotone F G hGm hWG)

end Mo164083Proof

theorem OMA.solution : type_of% @OMA.S_mo_164083.main := Mo164083Proof.main_proof
