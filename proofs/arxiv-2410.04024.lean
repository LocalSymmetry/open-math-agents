import OMAStatements.S_arxiv_2410_04024
import Mathlib.Data.ZMod.Basic

-- Problem: Second largest maximal cliques in small Paley graphs of square order
-- Upstream: formal-conjectures statements/arxiv-2410.04024.lean:0 (declaration OMA.S_arxiv_2410_04024.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Counterexample at q = 31 (31 = 3 mod 4, Odd 31, 25 <= 31):
-- In F_{31^2} = ZMod 31[i], D = F_31 is a maximal clique of size 31 and
-- C = {(0,1),(0,30)} union {(a,0) : a^2 + 1 is a square in F_31} is a maximal clique of size 17.
-- Hence secondMaxlSize (paley F961) >= 17 > 15 = conjSize 31.

namespace F961Disproof

open OMA.S_arxiv_2410_04024

structure F961 where
  re : ZMod 31
  im : ZMod 31
  deriving DecidableEq

lemma F961.ext {x y : F961} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

instance : Zero F961 := ⟨⟨0, 0⟩⟩
instance : One F961 := ⟨⟨1, 0⟩⟩
instance : Add F961 := ⟨fun x y => ⟨x.re + y.re, x.im + y.im⟩⟩
instance : Neg F961 := ⟨fun x => ⟨-x.re, -x.im⟩⟩
instance : Sub F961 := ⟨fun x y => ⟨x.re - y.re, x.im - y.im⟩⟩
instance : Mul F961 := ⟨fun x y => ⟨x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re⟩⟩

@[simp] lemma zero_re : (0 : F961).re = 0 := rfl
@[simp] lemma zero_im : (0 : F961).im = 0 := rfl
@[simp] lemma one_re : (1 : F961).re = 1 := rfl
@[simp] lemma one_im : (1 : F961).im = 0 := rfl
@[simp] lemma add_re (x y : F961) : (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im (x y : F961) : (x + y).im = x.im + y.im := rfl
@[simp] lemma neg_re (x : F961) : (-x).re = -x.re := rfl
@[simp] lemma neg_im (x : F961) : (-x).im = -x.im := rfl
@[simp] lemma sub_re (x y : F961) : (x - y).re = x.re - y.re := rfl
@[simp] lemma sub_im (x y : F961) : (x - y).im = x.im - y.im := rfl
@[simp] lemma mul_re (x y : F961) : (x * y).re = x.re * y.re - x.im * y.im := rfl
@[simp] lemma mul_im (x y : F961) : (x * y).im = x.re * y.im + x.im * y.re := rfl

def F961.norm (x : F961) : ZMod 31 := x.re * x.re + x.im * x.im

instance : Fact (Nat.Prime 31) := ⟨by decide⟩

def F961.inv (x : F961) : F961 := ⟨x.re * (F961.norm x)⁻¹, (-x.im) * (F961.norm x)⁻¹⟩

lemma sq_add_sq_eq_zero : ∀ a b : ZMod 31, a * a + b * b = 0 → a = 0 ∧ b = 0 := by decide

lemma F961.norm_ne_zero {x : F961} (hx : x ≠ 0) : F961.norm x ≠ 0 := by
  intro h
  have ⟨h1, h2⟩ := sq_add_sq_eq_zero x.re x.im h
  exact hx (F961.ext h1 h2)

instance : CommRing F961 where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by apply F961.ext <;> simp <;> ring
  zero_add a := by apply F961.ext <;> simp
  add_zero a := by apply F961.ext <;> simp
  add_comm a b := by apply F961.ext <;> simp <;> ring
  neg_add_cancel a := by apply F961.ext <;> simp
  sub_eq_add_neg a b := by apply F961.ext <;> simp <;> ring
  mul_assoc a b c := by apply F961.ext <;> simp <;> ring
  one_mul a := by apply F961.ext <;> simp
  mul_one a := by apply F961.ext <;> simp
  left_distrib a b c := by apply F961.ext <;> simp <;> ring
  right_distrib a b c := by apply F961.ext <;> simp <;> ring
  zero_mul a := by apply F961.ext <;> simp
  mul_zero a := by apply F961.ext <;> simp
  mul_comm a b := by apply F961.ext <;> simp <;> ring

instance : Field F961 where
  inv := F961.inv
  exists_pair_ne := ⟨0, 1, by decide⟩
  mul_inv_cancel a ha := by
    have hn : F961.norm a ≠ 0 := F961.norm_ne_zero ha
    apply F961.ext
    · change a.re * (a.re * (F961.norm a)⁻¹) - a.im * ((-a.im) * (F961.norm a)⁻¹) = 1
      have hcalc : a.re * (a.re * (F961.norm a)⁻¹) - a.im * ((-a.im) * (F961.norm a)⁻¹) =
          F961.norm a * (F961.norm a)⁻¹ := by
        dsimp [F961.norm]; ring
      rw [hcalc, mul_inv_cancel₀ hn]
    · change a.re * ((-a.im) * (F961.norm a)⁻¹) + a.im * (a.re * (F961.norm a)⁻¹) = 0
      ring
  inv_zero := by
    apply F961.ext
    · change (0 : ZMod 31) * (F961.norm 0)⁻¹ = 0; simp
    · change (-(0 : ZMod 31)) * (F961.norm 0)⁻¹ = 0; simp
  nnqsmul := _
  qsmul := _

def equivProd : F961 ≃ ZMod 31 × ZMod 31 where
  toFun x := (x.re, x.im)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype F961 := Fintype.ofEquiv (ZMod 31 × ZMod 31) equivProd.symm

lemma card_F961 : Fintype.card F961 = 31 ^ 2 := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, ZMod.card]
  norm_num

lemma norm_mul (x y : F961) : F961.norm (x * y) = F961.norm x * F961.norm y := by
  change (x.re * y.re - x.im * y.im) * (x.re * y.re - x.im * y.im) +
      (x.re * y.im + x.im * y.re) * (x.re * y.im + x.im * y.re) =
    (x.re * x.re + x.im * x.im) * (y.re * y.re + y.im * y.im)
  ring

lemma norm_neg (x : F961) : F961.norm (-x) = F961.norm x := by
  change (-x.re) * (-x.re) + (-x.im) * (-x.im) = x.re * x.re + x.im * x.im
  ring

def isSqNat : Nat → Bool
  | 0 | 1 | 2 | 4 | 5 | 7 | 8 | 9 | 10 | 14 | 16 | 18 | 19 | 20 | 25 | 28 => true
  | _ => false

def isSq31 (x : ZMod 31) : Bool := isSqNat x.val

lemma isSq31_mul_self : ∀ x : ZMod 31, isSq31 (x * x) = true := by decide

lemma isSq31_norm_of_isSquare {z : F961} (h : IsSquare z) : isSq31 (F961.norm z) = true := by
  rcases h with ⟨w, rfl⟩
  rw [norm_mul]
  exact isSq31_mul_self (F961.norm w)

lemma not_adj_of_isSq31_false {x y : F961} (h : isSq31 (F961.norm (x - y)) = false) :
    ¬ (paley F961).Adj x y := by
  intro hadj
  rw [paley, SimpleGraph.fromRel_adj] at hadj
  rcases hadj with ⟨_, hsq | hsq⟩
  · have h1 := isSq31_norm_of_isSquare hsq
    rw [h] at h1
    exact Bool.false_ne_true h1
  · have h1 := isSq31_norm_of_isSquare hsq
    rw [show y - x = -(x - y) by ring, norm_neg, h] at h1
    exact Bool.false_ne_true h1

lemma isMaxlClique_of_witness {S : Finset F961}
    (hcliq : (paley F961).IsClique (S : Set F961))
    (hmax : ∀ x : F961, x ∉ S → ∃ y ∈ S, ¬ (paley F961).Adj x y) :
    IsMaxlClique (paley F961) S := by
  refine ⟨hcliq, fun E hE hSE => Finset.Subset.antisymm hSE (fun x hxE => ?_)⟩
  by_contra hxS
  rcases hmax x hxS with ⟨y, hyS, hnadj⟩
  have hyE : y ∈ E := hSE hyS
  have hne : x ≠ y := fun h => hxS (h ▸ hyS)
  exact hnadj (hE hxE hyE hne)

lemma real_sq_or_neg_sq : ∀ c : ZMod 31, ∃ u : ZMod 31, u * u = c ∨ -(u * u) = c := by decide

lemma isSquare_real (c : ZMod 31) : IsSquare (⟨c, 0⟩ : F961) := by
  rcases real_sq_or_neg_sq c with ⟨u, hu | hu⟩
  · refine ⟨⟨u, 0⟩, F961.ext ?_ ?_⟩
    · change c = u * u - 0 * 0; rw [← hu]; ring
    · change 0 = u * 0 + 0 * u; ring
  · refine ⟨⟨0, u⟩, F961.ext ?_ ?_⟩
    · change c = 0 * 0 - u * u; rw [← hu]; ring
    · change 0 = 0 * u + u * 0; ring

-- Clique D = F_31 of size 31
def D : Finset F961 := Finset.univ.image (fun a : ZMod 31 => (⟨a, 0⟩ : F961))

lemma card_D : D.card = 31 := by
  rw [D, Finset.card_image_of_injective]
  · simp [ZMod.card]
  · intro a b h
    exact congrArg F961.re h

lemma not_sq_17_mul_sq : ∀ t : ZMod 31, t ≠ 0 → isSq31 (17 * (t * t)) = false := by decide

lemma isMaxlClique_D : IsMaxlClique (paley F961) D := by
  apply isMaxlClique_of_witness
  · intro x hx y hy hne
    rw [Finset.mem_coe, D, Finset.mem_image] at hx hy
    rcases hx with ⟨a, _, rfl⟩
    rcases hy with ⟨b, _, rfl⟩
    rw [paley, SimpleGraph.fromRel_adj]
    refine ⟨hne, Or.inl ?_⟩
    have hsub : (⟨a, 0⟩ : F961) - ⟨b, 0⟩ = ⟨a - b, 0⟩ := by
      apply F961.ext
      · change a - b = a - b; rfl
      · change (0 : ZMod 31) - 0 = 0; ring
    rw [hsub]
    exact isSquare_real (a - b)
  · intro x hx
    have him : x.im ≠ 0 := by
      intro h0
      apply hx
      rw [D, Finset.mem_image]
      exact ⟨x.re, Finset.mem_univ _, F961.ext rfl h0.symm⟩
    refine ⟨⟨x.re + 4 * x.im, 0⟩, ?_, ?_⟩
    · rw [D, Finset.mem_image]
      exact ⟨x.re + 4 * x.im, Finset.mem_univ _, rfl⟩
    · apply not_adj_of_isSq31_false
      have hnorm : F961.norm (x - ⟨x.re + 4 * x.im, 0⟩) = 17 * (x.im * x.im) := by
        change (x.re - (x.re + 4 * x.im)) * (x.re - (x.re + 4 * x.im)) +
            (x.im - 0) * (x.im - 0) = 17 * (x.im * x.im)
        ring
      rw [hnorm]
      exact not_sq_17_mul_sq x.im him

-- Clique C of size 17 (BEHW clique for q = 31)
def CReal : Finset (ZMod 31) := {0, 1, 2, 3, 7, 9, 10, 15, 16, 21, 22, 24, 28, 29, 30}

def C : Finset F961 := {⟨0, 1⟩, ⟨0, 30⟩} ∪ CReal.image (fun a => ⟨a, 0⟩)

lemma card_C : C.card = 17 := by decide

def sqrtCReal (a : ZMod 31) : ZMod 31 × ZMod 31 :=
  match a.val with
  | 0 => (4, 4)
  | 1 => (12, 22)
  | 2 => (2, 8)
  | 3 => (14, 10)
  | 7 => (15, 30)
  | 9 => (13, 6)
  | 10 => (11, 24)
  | 15 => (3, 26)
  | 16 => (5, 28)
  | 21 => (7, 20)
  | 22 => (6, 13)
  | 24 => (1, 16)
  | 28 => (10, 14)
  | 29 => (8, 2)
  | 30 => (9, 19)
  | _ => (0, 0)

lemma sqrtCReal_spec :
    ∀ a ∈ CReal,
      (sqrtCReal a).1 * (sqrtCReal a).1 - (sqrtCReal a).2 * (sqrtCReal a).2 = a ∧
      (sqrtCReal a).1 * (sqrtCReal a).2 + (sqrtCReal a).2 * (sqrtCReal a).1 = 1 := by
  decide

lemma isSquare_CReal_pos {a : ZMod 31} (ha : a ∈ CReal) : IsSquare (⟨a, 1⟩ : F961) := by
  have ⟨h1, h2⟩ := sqrtCReal_spec a ha
  refine ⟨⟨(sqrtCReal a).1, (sqrtCReal a).2⟩, F961.ext ?_ ?_⟩
  · change a = (sqrtCReal a).1 * (sqrtCReal a).1 - (sqrtCReal a).2 * (sqrtCReal a).2
    exact h1.symm
  · change 1 = (sqrtCReal a).1 * (sqrtCReal a).2 + (sqrtCReal a).2 * (sqrtCReal a).1
    exact h2.symm

lemma isSquare_CReal_neg {a : ZMod 31} (ha : a ∈ CReal) : IsSquare (⟨a, 30⟩ : F961) := by
  have ⟨h1, h2⟩ := sqrtCReal_spec a ha
  rcases hp : sqrtCReal a with ⟨u, v⟩
  rw [hp] at h1 h2
  refine ⟨⟨u, -v⟩, F961.ext ?_ ?_⟩
  · change a = u * u - (-v) * (-v)
    rw [← h1]; ring
  · change (30 : ZMod 31) = u * (-v) + (-v) * u
    have hneg : (30 : ZMod 31) = -(1 : ZMod 31) := by decide
    rw [hneg, ← h2]; ring

lemma isSquare_0_2 : IsSquare (⟨0, 2⟩ : F961) := by
  refine ⟨⟨1, 1⟩, F961.ext ?_ ?_⟩
  · change (0 : ZMod 31) = 1 * 1 - 1 * 1; ring
  · change (2 : ZMod 31) = 1 * 1 + 1 * 1; ring

def witnessList : List (ZMod 31 × ZMod 31) :=
  [(0, 1), (0, 30), (0, 0), (1, 0), (2, 0), (3, 0), (7, 0), (9, 0), (10, 0)]

lemma witnessList_mem_C : ∀ p ∈ witnessList, (⟨p.1, p.2⟩ : F961) ∈ C := by
  intro p hp
  simp only [witnessList, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [C, CReal]

def checkPair (a b : ZMod 31) : Bool :=
  if (a == 0 && (b == 1 || b == 30)) || (b == 0 && isSq31 (a * a + 1)) then
    true
  else
    witnessList.any fun p =>
      !isSq31 ((a - p.1) * (a - p.1) + (b - p.2) * (b - p.2))

lemma checkPair_all : ∀ a b : ZMod 31, checkPair a b = true := by decide

lemma mem_CReal_of_isSq31 : ∀ a : ZMod 31, isSq31 (a * a + 1) = true → a ∈ CReal := by decide

lemma isClique_C : (paley F961).IsClique (C : Set F961) := by
  intro x hx y hy hne
  rw [paley, SimpleGraph.fromRel_adj]
  refine ⟨hne, ?_⟩
  rw [Finset.mem_coe, C, Finset.mem_union] at hx hy
  rcases hx with hx1 | hx2
  · rw [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hy with hy1 | hy2
    · rw [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl
      · exact (hne rfl).elim
      · left
        have hsub : (⟨0, 1⟩ : F961) - ⟨0, 30⟩ = ⟨0, 2⟩ := by decide
        rw [hsub]; exact isSquare_0_2
      · right
        have hsub : (⟨0, 1⟩ : F961) - ⟨0, 30⟩ = ⟨0, 2⟩ := by decide
        rw [hsub]; exact isSquare_0_2
      · exact (hne rfl).elim
    · rw [Finset.mem_image] at hy2
      rcases hy2 with ⟨b, hb, rfl⟩
      rcases hx1 with rfl | rfl
      · right
        have hsub : (⟨b, 0⟩ : F961) - ⟨0, 1⟩ = ⟨b, 30⟩ := by
          apply F961.ext
          · change b - 0 = b; ring
          · change (0 : ZMod 31) - 1 = 30; decide
        rw [hsub]; exact isSquare_CReal_neg hb
      · right
        have hsub : (⟨b, 0⟩ : F961) - ⟨0, 30⟩ = ⟨b, 1⟩ := by
          apply F961.ext
          · change b - 0 = b; ring
          · change (0 : ZMod 31) - 30 = 1; decide
        rw [hsub]; exact isSquare_CReal_pos hb
  · rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨a, ha, rfl⟩
    rcases hy with hy1 | hy2
    · rw [Finset.mem_insert, Finset.mem_singleton] at hy1
      rcases hy1 with rfl | rfl
      · left
        have hsub : (⟨a, 0⟩ : F961) - ⟨0, 1⟩ = ⟨a, 30⟩ := by
          apply F961.ext
          · change a - 0 = a; ring
          · change (0 : ZMod 31) - 1 = 30; decide
        rw [hsub]; exact isSquare_CReal_neg ha
      · left
        have hsub : (⟨a, 0⟩ : F961) - ⟨0, 30⟩ = ⟨a, 1⟩ := by
          apply F961.ext
          · change a - 0 = a; ring
          · change (0 : ZMod 31) - 30 = 1; decide
        rw [hsub]; exact isSquare_CReal_pos ha
    · rw [Finset.mem_image] at hy2
      rcases hy2 with ⟨b, _, rfl⟩
      left
      have hsub : (⟨a, 0⟩ : F961) - ⟨b, 0⟩ = ⟨a - b, 0⟩ := by
        apply F961.ext
        · change a - b = a - b; rfl
        · change (0 : ZMod 31) - 0 = 0; ring
      rw [hsub]
      exact isSquare_real (a - b)

lemma isMaxlClique_C : IsMaxlClique (paley F961) C := by
  apply isMaxlClique_of_witness isClique_C
  intro x hx
  have hchk := checkPair_all x.re x.im
  unfold checkPair at hchk
  have hcond :
      ((x.re == 0 && (x.im == 1 || x.im == 30)) || (x.im == 0 && isSq31 (x.re * x.re + 1))) =
      false := by
    cases hc : ((x.re == 0 && (x.im == 1 || x.im == 30)) ||
        (x.im == 0 && isSq31 (x.re * x.re + 1)))
    · rfl
    · exfalso
      apply hx
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      rcases hc with ⟨hre, him | him⟩ | ⟨him, hsq⟩
      · have : x = ⟨0, 1⟩ := F961.ext hre him
        rw [this]; simp [C]
      · have : x = ⟨0, 30⟩ := F961.ext hre him
        rw [this]; simp [C]
      · have hmem : x.re ∈ CReal := mem_CReal_of_isSq31 x.re hsq
        rw [C, Finset.mem_union]
        right
        rw [Finset.mem_image]
        exact ⟨x.re, hmem, F961.ext rfl him.symm⟩
  rw [hcond] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte, List.any_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨p, hp, hnsq⟩
  refine ⟨⟨p.1, p.2⟩, witnessList_mem_C p hp, ?_⟩
  apply not_adj_of_isSq31_false
  exact hnsq

end F961Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04024.main) := by
  intro hmain
  have h31 := hmain 31 F961Disproof.F961 F961Disproof.card_F961 ⟨15, by norm_num⟩ (by omega)
  have heq : OMA.S_arxiv_2410_04024.secondMaxlSize
      (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) =
      OMA.S_arxiv_2410_04024.conjSize 31 := h31.1
  have hconj : OMA.S_arxiv_2410_04024.conjSize 31 = 15 := by decide
  have hmem : 17 ∈ {s | ∃ C, OMA.S_arxiv_2410_04024.IsMaxlClique
      (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) C ∧ C.card = s ∧
      ∃ D, OMA.S_arxiv_2410_04024.IsMaxlClique
        (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) D ∧ s < D.card} :=
    ⟨F961Disproof.C, F961Disproof.isMaxlClique_C, F961Disproof.card_C,
      F961Disproof.D, F961Disproof.isMaxlClique_D, by rw [F961Disproof.card_D]; omega⟩
  have hbdd : BddAbove {s | ∃ C, OMA.S_arxiv_2410_04024.IsMaxlClique
      (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) C ∧ C.card = s ∧
      ∃ D, OMA.S_arxiv_2410_04024.IsMaxlClique
        (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) D ∧ s < D.card} := by
    refine ⟨Fintype.card F961Disproof.F961, ?_⟩
    rintro s ⟨C, _, rfl, _⟩
    exact Finset.card_le_univ C
  have hle : 17 ≤ OMA.S_arxiv_2410_04024.secondMaxlSize
      (OMA.S_arxiv_2410_04024.paley F961Disproof.F961) :=
    le_csSup hbdd hmem
  rw [heq, hconj] at hle
  omega
