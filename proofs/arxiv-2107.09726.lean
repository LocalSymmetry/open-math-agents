import OMAStatements.S_arxiv_2107_09726

-- Problem: The Foata-Fuchs proof of Cayley's formula, and its probabilistic uses
-- Upstream: formal-conjectures statements/arxiv-2107.09726.lean:0 (declaration OMA.S_arxiv_2107_09726.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Algebraic generating-function proof:
-- Define coefficient-wise Nonneg / Le on TreePoly n = MvPolynomial (Degree n) Z.
-- By induction on height h, T(h) = trees n h satisfies:
--   (1) 0 <= T(h) <= T(h+1),
--   (2) D_k T(h) <= T(h)^k * D_0 T(h),
--   (3) D_a T(h) * D_b T(h) <= D_{a+b} T(h) * D_0 T(h),
--   (4) D_a D_b T(h) <= D_{a+b} D_0 T(h).
-- Applying remaining mark derivatives and reading coeff 0 gives heightCDF e t <= heightCDF d t.

namespace TreeHeightOrder

open OMA.S_arxiv_2107_09726 MvPolynomial

def Nonneg {n : ℕ} (p : TreePoly n) : Prop :=
  ∀ m : Degree n →₀ ℕ, 0 ≤ MvPolynomial.coeff m p

def Le {n : ℕ} (p q : TreePoly n) : Prop :=
  Nonneg (q - p)

lemma nonneg_zero {n : ℕ} : Nonneg (0 : TreePoly n) := by
  intro m; simp

lemma nonneg_C {n : ℕ} {c : ℤ} (hc : 0 ≤ c) : Nonneg (MvPolynomial.C c : TreePoly n) := by
  intro m
  rw [MvPolynomial.coeff_C]
  split_ifs <;> linarith

lemma nonneg_one {n : ℕ} : Nonneg (1 : TreePoly n) := by
  simpa using (nonneg_C (n := n) (c := 1) (by norm_num))

lemma nonneg_X {n : ℕ} (i : Degree n) : Nonneg (MvPolynomial.X i : TreePoly n) := by
  intro m
  rw [MvPolynomial.coeff_X]
  split_ifs <;> norm_num

lemma nonneg_add {n : ℕ} {p q : TreePoly n} (hp : Nonneg p) (hq : Nonneg q) :
    Nonneg (p + q) := by
  intro m
  rw [MvPolynomial.coeff_add]
  exact add_nonneg (hp m) (hq m)

lemma nonneg_mul {n : ℕ} {p q : TreePoly n} (hp : Nonneg p) (hq : Nonneg q) :
    Nonneg (p * q) := by
  intro m
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma nonneg_pow {n : ℕ} {p : TreePoly n} (hp : Nonneg p) : ∀ k : ℕ, Nonneg (p ^ k)
  | 0 => by simpa using nonneg_one
  | k + 1 => by
      rw [pow_succ]
      exact nonneg_mul (nonneg_pow hp k) hp

lemma nonneg_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → TreePoly n)
    (hf : ∀ i ∈ s, Nonneg (f i)) : Nonneg (∑ i ∈ s, f i) := by
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun i hi => hf i hi m

lemma nonneg_pderiv {n : ℕ} (i : Degree n) {p : TreePoly n} (hp : Nonneg p) :
    Nonneg (MvPolynomial.pderiv i p) := by
  intro m
  rw [MvPolynomial.coeff_pderiv]
  exact mul_nonneg (hp _) (by positivity)

lemma le_refl' {n : ℕ} (p : TreePoly n) : Le p p := by
  simpa [Le] using nonneg_zero

lemma le_trans' {n : ℕ} {p q r : TreePoly n} (h1 : Le p q) (h2 : Le q r) : Le p r := by
  have heq : r - p = (r - q) + (q - p) := by ring
  unfold Le at *
  rw [heq]
  exact nonneg_add h2 h1

lemma nonneg_of_le {n : ℕ} {p q : TreePoly n} (hp : Nonneg p) (h : Le p q) : Nonneg q := by
  have heq : q = p + (q - p) := by ring
  rw [heq]
  exact nonneg_add hp h

lemma le_pow_of_le {n : ℕ} {p q : TreePoly n} (hp : Nonneg p) (h : Le p q) :
    ∀ k : ℕ, Le (p ^ k) (q ^ k)
  | 0 => by simpa using le_refl' (1 : TreePoly n)
  | k + 1 => by
      have hq : Nonneg q := nonneg_of_le hp h
      have ih := le_pow_of_le hp h k
      have heq : q ^ (k + 1) - p ^ (k + 1) = q ^ k * (q - p) + (q ^ k - p ^ k) * p := by
        rw [pow_succ, pow_succ]; ring
      unfold Le
      rw [heq]
      exact nonneg_add (nonneg_mul (nonneg_pow hq k) h) (nonneg_mul ih hp)

lemma le_pderiv {n : ℕ} (i : Degree n) {p q : TreePoly n} (h : Le p q) :
    Le (MvPolynomial.pderiv i p) (MvPolynomial.pderiv i q) := by
  unfold Le at *
  rw [← map_sub]
  exact nonneg_pderiv i h

lemma pderiv_comm {n : ℕ} (i j : Degree n) (p : TreePoly n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j p) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i p) := by
  by_cases hij : i = j
  · subst hij; rfl
  · apply MvPolynomial.ext
    intro m
    rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
      MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv]
    have h1 : (m + Finsupp.single i (1 : ℕ)) j = m j := by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg hij, add_zero]
    have h2 : (m + Finsupp.single j (1 : ℕ)) i = m i := by
      rw [Finsupp.add_apply, Finsupp.single_apply, if_neg (Ne.symm hij), add_zero]
    have h3 : m + Finsupp.single i (1 : ℕ) + Finsupp.single j (1 : ℕ) =
        m + Finsupp.single j (1 : ℕ) + Finsupp.single i (1 : ℕ) := add_right_comm _ _ _
    rw [h1, h2, h3]
    ring

lemma mark_cons {n : ℕ} (i : Degree n) (l : List (Degree n)) (p : TreePoly n) :
    mark (i :: l) p = mark l (MvPolynomial.pderiv i p) := rfl

lemma mark_perm {n : ℕ} {u v : List (Degree n)} (h : u.Perm v) :
    ∀ p : TreePoly n, mark u p = mark v p := by
  induction h with
  | nil => intro p; rfl
  | cons x _ ih =>
      intro p
      rw [mark_cons, mark_cons]
      exact ih _
  | swap x y l =>
      intro p
      rw [mark_cons, mark_cons, mark_cons, mark_cons, pderiv_comm]
  | trans _ _ ih1 ih2 =>
      intro p
      exact (ih1 p).trans (ih2 p)

lemma le_mark {n : ℕ} (l : List (Degree n)) {p q : TreePoly n} (h : Le p q) :
    Le (mark l p) (mark l q) := by
  induction l generalizing p q with
  | nil => exact h
  | cons i l ih =>
      rw [mark_cons, mark_cons]
      exact ih (le_pderiv i h)

noncomputable def S (n h : ℕ) : TreePoly n :=
  ∑ j : Degree n, MvPolynomial.C (j.val : ℤ) * MvPolynomial.X j * (trees n h) ^ (j.val - 1)

noncomputable def R (n h : ℕ) : TreePoly n :=
  ∑ j : Degree n,
    MvPolynomial.C ((j.val : ℤ) * ((j.val - 1 : ℕ) : ℤ)) * MvPolynomial.X j *
      (trees n h) ^ (j.val - 2)

lemma nonneg_trees (n : ℕ) : ∀ h : ℕ, Nonneg (trees n h)
  | 0 => by rw [trees.eq_1]; exact nonneg_zero
  | h + 1 => by
      rw [trees.eq_2]
      exact nonneg_sum Finset.univ _ fun j _ =>
        nonneg_mul (nonneg_X j) (nonneg_pow (nonneg_trees n h) j.val)

lemma nonneg_S (n h : ℕ) : Nonneg (S n h) :=
  nonneg_sum Finset.univ _ fun j _ =>
    nonneg_mul
      (nonneg_mul (nonneg_C (Int.natCast_nonneg _)) (nonneg_X j))
      (nonneg_pow (nonneg_trees n h) _)

lemma nonneg_R (n h : ℕ) : Nonneg (R n h) :=
  nonneg_sum Finset.univ _ fun j _ =>
    nonneg_mul
      (nonneg_mul (nonneg_C (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)))
        (nonneg_X j))
      (nonneg_pow (nonneg_trees n h) _)

lemma nonneg_pderiv_trees (n h : ℕ) (i : Degree n) :
    Nonneg (MvPolynomial.pderiv i (trees n h)) :=
  nonneg_pderiv i (nonneg_trees n h)

lemma trees_le_succ (n : ℕ) : ∀ h : ℕ, Le (trees n h) (trees n (h + 1))
  | 0 => by
      unfold Le
      rw [trees.eq_1, sub_zero]
      exact nonneg_trees n 1
  | h + 1 => by
      have ih := trees_le_succ n h
      unfold Le
      have hsub : trees n (h + 2) - trees n (h + 1) =
          ∑ j : Degree n, MvPolynomial.X j * (trees n (h + 1) ^ j.val - trees n h ^ j.val) := by
        rw [trees.eq_2 n (h + 1)]
        conv_lhs => rhs; rw [trees.eq_2 n h]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hsub]
      exact nonneg_sum Finset.univ _ fun j _ =>
        nonneg_mul (nonneg_X j) (le_pow_of_le (nonneg_trees n h) ih j.val)

lemma pderiv_trees_succ (n h : ℕ) (i : Degree n) :
    MvPolynomial.pderiv i (trees n (h + 1)) =
      (trees n h) ^ i.val + S n h * MvPolynomial.pderiv i (trees n h) := by
  rw [trees.eq_2, map_sum]
  have hterm : ∀ j : Degree n,
      MvPolynomial.pderiv i (MvPolynomial.X j * (trees n h) ^ j.val) =
        Pi.single i (1 : TreePoly n) j * (trees n h) ^ j.val +
          (MvPolynomial.C (j.val : ℤ) * MvPolynomial.X j * (trees n h) ^ (j.val - 1)) *
            MvPolynomial.pderiv i (trees n h) := by
    intro j
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_pow]
    have hc : ((j.val : ℕ) : TreePoly n) = MvPolynomial.C (j.val : ℤ) := by simp
    rw [hc]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · rw [S, Finset.sum_mul]

lemma pderiv_S (n h : ℕ) (k : Degree n) :
    MvPolynomial.pderiv k (S n h) =
      MvPolynomial.C (k.val : ℤ) * (trees n h) ^ (k.val - 1) +
        R n h * MvPolynomial.pderiv k (trees n h) := by
  rw [S, map_sum]
  have hterm : ∀ j : Degree n,
      MvPolynomial.pderiv k
          (MvPolynomial.C (j.val : ℤ) * MvPolynomial.X j * (trees n h) ^ (j.val - 1)) =
        MvPolynomial.C (j.val : ℤ) * ((Pi.single k 1 : Degree n → TreePoly n) j) *
            (trees n h) ^ (j.val - 1) +
          (MvPolynomial.C ((j.val : ℤ) * ((j.val - 1 : ℕ) : ℤ)) * MvPolynomial.X j *
            (trees n h) ^ (j.val - 2)) * MvPolynomial.pderiv k (trees n h) := by
    intro j
    rw [mul_assoc, MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
      MvPolynomial.pderiv_pow]
    have hc : (((j.val - 1 : ℕ) : TreePoly n)) = MvPolynomial.C ((j.val - 1 : ℕ) : ℤ) := by simp
    have hsub : j.val - 1 - 1 = j.val - 2 := Nat.sub_sub j.val 1 1
    rw [hc, hsub, map_mul]
    ring
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Pi.single_eq_of_ne hjk]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · rw [R, Finset.sum_mul]

lemma pderiv_pderiv_trees_succ (n h : ℕ) (k i : Degree n) :
    MvPolynomial.pderiv k (MvPolynomial.pderiv i (trees n (h + 1))) =
      MvPolynomial.C (i.val : ℤ) * (trees n h) ^ (i.val - 1) * MvPolynomial.pderiv k (trees n h) +
      MvPolynomial.C (k.val : ℤ) * (trees n h) ^ (k.val - 1) * MvPolynomial.pderiv i (trees n h) +
      R n h * (MvPolynomial.pderiv k (trees n h) * MvPolynomial.pderiv i (trees n h)) +
      S n h * MvPolynomial.pderiv k (MvPolynomial.pderiv i (trees n h)) := by
  rw [pderiv_trees_succ, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_mul, pderiv_S]
  have hc : ((i.val : ℕ) : TreePoly n) = MvPolynomial.C (i.val : ℤ) := by simp
  rw [hc]
  ring

lemma pderiv_le_pow_mul_pderiv_zero (n : ℕ) (k : Degree n) :
    ∀ h : ℕ, Le (MvPolynomial.pderiv k (trees n h))
      ((trees n h) ^ k.val * MvPolynomial.pderiv 0 (trees n h))
  | 0 => by
      unfold Le
      rw [trees.eq_1, map_zero, map_zero, mul_zero, sub_zero]
      exact nonneg_zero
  | h + 1 => by
      have ih := pderiv_le_pow_mul_pderiv_zero n k h
      have hpow : Le ((trees n h) ^ k.val) ((trees n (h + 1)) ^ k.val) :=
        le_pow_of_le (nonneg_trees n h) (trees_le_succ n h) k.val
      unfold Le
      rw [pderiv_trees_succ n h 0, pderiv_trees_succ n h k]
      have h0 : ((0 : Degree n).val) = 0 := rfl
      rw [h0, pow_zero]
      have heq :
          trees n (h + 1) ^ k.val * (1 + S n h * MvPolynomial.pderiv 0 (trees n h)) -
            (trees n h ^ k.val + S n h * MvPolynomial.pderiv k (trees n h)) =
          (trees n (h + 1) ^ k.val - trees n h ^ k.val) +
          S n h * (trees n (h + 1) ^ k.val - trees n h ^ k.val) *
            MvPolynomial.pderiv 0 (trees n h) +
          S n h * (trees n h ^ k.val * MvPolynomial.pderiv 0 (trees n h) -
            MvPolynomial.pderiv k (trees n h)) := by ring
      rw [heq]
      refine nonneg_add (nonneg_add hpow ?_) ?_
      · exact nonneg_mul (nonneg_mul (nonneg_S n h) hpow) (nonneg_pderiv_trees n h 0)
      · exact nonneg_mul (nonneg_S n h) ih

lemma nonneg_cross_q (n : ℕ) (a b c : Degree n) (hc : c.val = a.val + b.val) :
    ∀ (h : ℕ) (q : TreePoly n), Le (trees n h) q →
      Nonneg (q ^ c.val * MvPolynomial.pderiv 0 (trees n h) + MvPolynomial.pderiv c (trees n h) -
        q ^ a.val * MvPolynomial.pderiv b (trees n h) -
        q ^ b.val * MvPolynomial.pderiv a (trees n h))
  | 0, q, _ => by
      rw [trees.eq_1, map_zero, map_zero, map_zero, map_zero]
      have : q ^ c.val * (0 : TreePoly n) + 0 - q ^ a.val * 0 - q ^ b.val * 0 = 0 := by ring
      rw [this]
      exact nonneg_zero
  | h + 1, q, hq => by
      have hq' : Le (trees n h) q := le_trans' (trees_le_succ n h) hq
      have ih := nonneg_cross_q n a b c hc h q hq'
      have ha : Nonneg (q ^ a.val - (trees n h) ^ a.val) :=
        le_pow_of_le (nonneg_trees n h) hq' a.val
      have hb : Nonneg (q ^ b.val - (trees n h) ^ b.val) :=
        le_pow_of_le (nonneg_trees n h) hq' b.val
      rw [pderiv_trees_succ n h 0, pderiv_trees_succ n h c,
        pderiv_trees_succ n h b, pderiv_trees_succ n h a]
      have h0 : ((0 : Degree n).val) = 0 := rfl
      rw [h0, pow_zero, hc, pow_add, pow_add]
      have heq :
          q ^ a.val * q ^ b.val * (1 + S n h * MvPolynomial.pderiv 0 (trees n h)) +
            (trees n h ^ a.val * trees n h ^ b.val + S n h * MvPolynomial.pderiv c (trees n h)) -
          q ^ a.val * (trees n h ^ b.val + S n h * MvPolynomial.pderiv b (trees n h)) -
          q ^ b.val * (trees n h ^ a.val + S n h * MvPolynomial.pderiv a (trees n h)) =
          (q ^ a.val - trees n h ^ a.val) * (q ^ b.val - trees n h ^ b.val) +
          S n h * (q ^ a.val * q ^ b.val * MvPolynomial.pderiv 0 (trees n h) +
            MvPolynomial.pderiv c (trees n h) -
            q ^ a.val * MvPolynomial.pderiv b (trees n h) -
            q ^ b.val * MvPolynomial.pderiv a (trees n h)) := by ring
      rw [heq]
      refine nonneg_add (nonneg_mul ha hb) ?_
      rw [← pow_add, ← hc]
      exact nonneg_mul (nonneg_S n h) ih

lemma pderiv_prod_le (n : ℕ) (a b c : Degree n) (hc : c.val = a.val + b.val) :
    ∀ h : ℕ, Le (MvPolynomial.pderiv a (trees n h) * MvPolynomial.pderiv b (trees n h))
      (MvPolynomial.pderiv c (trees n h) * MvPolynomial.pderiv 0 (trees n h))
  | 0 => by
      unfold Le
      rw [trees.eq_1, map_zero, map_zero, map_zero, map_zero]
      simp [nonneg_zero]
  | h + 1 => by
      have ih := pderiv_prod_le n a b c hc h
      have hcross := nonneg_cross_q n a b c hc h (trees n h) (le_refl' _)
      unfold Le
      rw [pderiv_trees_succ n h c, pderiv_trees_succ n h 0,
        pderiv_trees_succ n h a, pderiv_trees_succ n h b]
      have h0 : ((0 : Degree n).val) = 0 := rfl
      have hpow : (trees n h) ^ c.val = (trees n h) ^ a.val * (trees n h) ^ b.val := by
        rw [hc, pow_add]
      rw [h0, pow_zero]
      have heq :
          (trees n h ^ c.val + S n h * MvPolynomial.pderiv c (trees n h)) *
            (1 + S n h * MvPolynomial.pderiv 0 (trees n h)) -
          (trees n h ^ a.val + S n h * MvPolynomial.pderiv a (trees n h)) *
            (trees n h ^ b.val + S n h * MvPolynomial.pderiv b (trees n h)) =
          S n h * (trees n h ^ c.val * MvPolynomial.pderiv 0 (trees n h) +
            MvPolynomial.pderiv c (trees n h) -
            trees n h ^ a.val * MvPolynomial.pderiv b (trees n h) -
            trees n h ^ b.val * MvPolynomial.pderiv a (trees n h)) +
          S n h * (S n h * (MvPolynomial.pderiv c (trees n h) * MvPolynomial.pderiv 0 (trees n h) -
            MvPolynomial.pderiv a (trees n h) * MvPolynomial.pderiv b (trees n h))) := by
        rw [hpow]; ring
      rw [heq]
      exact nonneg_add (nonneg_mul (nonneg_S n h) hcross)
        (nonneg_mul (nonneg_S n h) (nonneg_mul (nonneg_S n h) ih))

lemma pderiv_split_le (n : ℕ) (a b c : Degree n)
    (ha : 0 < a.val) (hb : 0 < b.val) (hc : c.val = a.val + b.val) :
    ∀ h : ℕ, Le (MvPolynomial.pderiv a (MvPolynomial.pderiv b (trees n h)))
      (MvPolynomial.pderiv c (MvPolynomial.pderiv 0 (trees n h)))
  | 0 => by
      unfold Le
      rw [trees.eq_1, map_zero, map_zero, map_zero, map_zero, sub_zero]
      exact nonneg_zero
  | h + 1 => by
      have ih := pderiv_split_le n a b c ha hb hc h
      have hda := pderiv_le_pow_mul_pderiv_zero n a h
      have hdb := pderiv_le_pow_mul_pderiv_zero n b h
      have hprod := pderiv_prod_le n a b c hc h
      unfold Le
      rw [pderiv_pderiv_trees_succ n h c 0, pderiv_pderiv_trees_succ n h a b]
      have h0 : ((0 : Degree n).val) = 0 := rfl
      have hC0 : (MvPolynomial.C ((0 : Degree n).val : ℤ) : TreePoly n) = 0 := by
        rw [h0]; simp
      have hCsum : (MvPolynomial.C (c.val : ℤ) : TreePoly n) =
          MvPolynomial.C (a.val : ℤ) + MvPolynomial.C (b.val : ℤ) := by
        rw [← map_add]; congr 1; exact_mod_cast hc
      have hc1 : c.val - 1 = (a.val - 1) + b.val := by omega
      have hc2 : c.val - 1 = (b.val - 1) + a.val := by omega
      have hpow1 : (trees n h) ^ (c.val - 1) = (trees n h) ^ (a.val - 1) * (trees n h) ^ b.val := by
        rw [hc1, pow_add]
      have hpow2 : (trees n h) ^ (c.val - 1) = (trees n h) ^ (b.val - 1) * (trees n h) ^ a.val := by
        rw [hc2, pow_add]
      have heq :
          (MvPolynomial.C ((0 : Degree n).val : ℤ) * trees n h ^ ((0 : Degree n).val - 1) *
              MvPolynomial.pderiv c (trees n h) +
            MvPolynomial.C (c.val : ℤ) * trees n h ^ (c.val - 1) *
              MvPolynomial.pderiv 0 (trees n h) +
            R n h * (MvPolynomial.pderiv c (trees n h) * MvPolynomial.pderiv 0 (trees n h)) +
            S n h * MvPolynomial.pderiv c (MvPolynomial.pderiv 0 (trees n h))) -
          (MvPolynomial.C (b.val : ℤ) * trees n h ^ (b.val - 1) *
              MvPolynomial.pderiv a (trees n h) +
            MvPolynomial.C (a.val : ℤ) * trees n h ^ (a.val - 1) *
              MvPolynomial.pderiv b (trees n h) +
            R n h * (MvPolynomial.pderiv a (trees n h) * MvPolynomial.pderiv b (trees n h)) +
            S n h * MvPolynomial.pderiv a (MvPolynomial.pderiv b (trees n h))) =
          MvPolynomial.C (a.val : ℤ) * trees n h ^ (a.val - 1) *
            (trees n h ^ b.val * MvPolynomial.pderiv 0 (trees n h) -
              MvPolynomial.pderiv b (trees n h)) +
          MvPolynomial.C (b.val : ℤ) * trees n h ^ (b.val - 1) *
            (trees n h ^ a.val * MvPolynomial.pderiv 0 (trees n h) -
              MvPolynomial.pderiv a (trees n h)) +
          R n h * (MvPolynomial.pderiv c (trees n h) * MvPolynomial.pderiv 0 (trees n h) -
            MvPolynomial.pderiv a (trees n h) * MvPolynomial.pderiv b (trees n h)) +
          S n h * (MvPolynomial.pderiv c (MvPolynomial.pderiv 0 (trees n h)) -
            MvPolynomial.pderiv a (MvPolynomial.pderiv b (trees n h))) := by
        rw [hC0, hCsum]
        have hsplit : (MvPolynomial.C (a.val : ℤ) + MvPolynomial.C (b.val : ℤ)) *
            trees n h ^ (c.val - 1) =
            MvPolynomial.C (a.val : ℤ) * (trees n h ^ (a.val - 1) * trees n h ^ b.val) +
            MvPolynomial.C (b.val : ℤ) * (trees n h ^ (b.val - 1) * trees n h ^ a.val) := by
          rw [add_mul]
          congr 1
          · rw [hpow1]
          · rw [hpow2]
        rw [hsplit]
        ring
      rw [heq]
      refine nonneg_add (nonneg_add (nonneg_add ?_ ?_) ?_) ?_
      · exact nonneg_mul
          (nonneg_mul (nonneg_C (Int.natCast_nonneg _)) (nonneg_pow (nonneg_trees n h) _)) hdb
      · exact nonneg_mul
          (nonneg_mul (nonneg_C (Int.natCast_nonneg _)) (nonneg_pow (nonneg_trees n h) _)) hda
      · exact nonneg_mul (nonneg_R n h) hprod
      · exact nonneg_mul (nonneg_S n h) ih

lemma mark_step_le {n : ℕ} {u v : List (Degree n)} (hstep : u.Perm v ∨ Split u v) (h : ℕ) :
    Le (mark v (trees n h)) (mark u (trees n h)) := by
  rcases hstep with hperm | ⟨a, b, c, rest, ha, hb, hc, hu, hv⟩
  · rw [mark_perm hperm]
    exact le_refl' _
  · rw [mark_perm hu, mark_perm hv, mark_cons, mark_cons, mark_cons, mark_cons,
      pderiv_comm 0 c, pderiv_comm b a]
    exact le_mark rest (pderiv_split_le n a b c ha hb hc h)

lemma mark_order_le {n : ℕ} {d e : List (Degree n)}
    (hrel : Relation.ReflTransGen (fun u v => u.Perm v ∨ Split u v) d e) (h : ℕ) :
    Le (mark e (trees n h)) (mark d (trees n h)) := by
  induction hrel with
  | refl => exact le_refl' _
  | tail _ hstep ih => exact le_trans' (mark_step_le hstep h) ih

end TreeHeightOrder

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_09726.main := by
  intro n d e _ _ _ _ _ hrel t
  unfold OMA.S_arxiv_2107_09726.heightCDF
  split_ifs with ht
  · exact le_refl 0
  · have hle := TreeHeightOrder.mark_order_le hrel (⌊t⌋₊ + 1)
    have hcoeff : 0 ≤ MvPolynomial.coeff 0
        (OMA.S_arxiv_2107_09726.mark d (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1)) -
         OMA.S_arxiv_2107_09726.mark e (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1))) := hle 0
    rw [MvPolynomial.coeff_sub] at hcoeff
    have hint : MvPolynomial.coeff 0
          (OMA.S_arxiv_2107_09726.mark e (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1))) ≤
        MvPolynomial.coeff 0
          (OMA.S_arxiv_2107_09726.mark d (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1))) := by
      linarith
    have hreal : ((MvPolynomial.coeff 0
          (OMA.S_arxiv_2107_09726.mark e (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1))) : ℤ) : ℝ) ≤
        ((MvPolynomial.coeff 0
          (OMA.S_arxiv_2107_09726.mark d (OMA.S_arxiv_2107_09726.trees n (⌊t⌋₊ + 1))) : ℤ) : ℝ) :=
      Int.cast_le.mpr hint
    exact div_le_div_of_nonneg_right hreal (Nat.cast_nonneg _)
