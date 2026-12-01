import OMAStatements.S_mo_311941

-- Disproof of MathOverflow 311941 against waiting PR 121407 (mod 9 = 6, verified faithful).
-- Counterexample: K = Q(sqrt(-7), sqrt(17)) realized directly as 4-tuples (a, b, c, d) in Q^4
-- with u^2 = -7, v^2 = 17. Its ring of integers is Z[alpha, beta] where alpha = (1+u)/2,
-- beta = (1+v)/2, with surjective ring hom phi : O_K -> (Fin 4 -> ZMod 2) having ker phi = 2 O_K.
-- Taking O = Z + 2 O_K = phi^-1(Delta) and A = 2 * phi^-1(W) where
-- W = {w : Fin 4 -> ZMod 2 | w 0 + w 1 + w 2 = 0 /\ w 3 = w 2}, we get A <= O, End(A) = O,
-- A O_K = 2 O_K, and W contains no unit (1, 1, 1, 1). For any unit I <= A with I O_K = 2 O_K
-- and inverse J (I * J = 1), every y in J has 2 * y in O_K and every a in I, y in J satisfies
-- phi(a * y) = phi(a/2) * phi(2y) in Delta cap (W * ZMod2^4) = {0}, so I * J <= 2 O_K,
-- contradicting 1 in I * J.

open NumberField

namespace Mo311941Proof

structure K4 where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  deriving DecidableEq

lemma K4.ext_iff {x y : K4} :
    x = y ↔ x.c0 = y.c0 ∧ x.c1 = y.c1 ∧ x.c2 = y.c2 ∧ x.c3 = y.c3 := by
  cases x; cases y; simp

lemma K4.mk_ext {x y : K4} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1)
    (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) : x = y :=
  K4.ext_iff.mpr ⟨h0, h1, h2, h3⟩

def K4.ofRat (q : ℚ) : K4 := ⟨q, 0, 0, 0⟩

instance : Zero K4 := ⟨⟨0, 0, 0, 0⟩⟩
instance : One K4 := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add K4 := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3⟩⟩
instance : Neg K4 := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c3⟩⟩
instance : Sub K4 := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3⟩⟩
instance : Mul K4 := ⟨fun x y =>
  ⟨x.c0 * y.c0 - 7 * x.c1 * y.c1 + 17 * x.c2 * y.c2 - 119 * x.c3 * y.c3,
   x.c0 * y.c1 + x.c1 * y.c0 + 17 * x.c2 * y.c3 + 17 * x.c3 * y.c2,
   x.c0 * y.c2 - 7 * x.c1 * y.c3 + x.c2 * y.c0 - 7 * x.c3 * y.c1,
   x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0⟩⟩

@[simp] lemma K4.zero_c0 : (0 : K4).c0 = 0 := rfl
@[simp] lemma K4.zero_c1 : (0 : K4).c1 = 0 := rfl
@[simp] lemma K4.zero_c2 : (0 : K4).c2 = 0 := rfl
@[simp] lemma K4.zero_c3 : (0 : K4).c3 = 0 := rfl

@[simp] lemma K4.one_c0 : (1 : K4).c0 = 1 := rfl
@[simp] lemma K4.one_c1 : (1 : K4).c1 = 0 := rfl
@[simp] lemma K4.one_c2 : (1 : K4).c2 = 0 := rfl
@[simp] lemma K4.one_c3 : (1 : K4).c3 = 0 := rfl

@[simp] lemma K4.add_c0 (x y : K4) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma K4.add_c1 (x y : K4) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma K4.add_c2 (x y : K4) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma K4.add_c3 (x y : K4) : (x + y).c3 = x.c3 + y.c3 := rfl

@[simp] lemma K4.neg_c0 (x : K4) : (-x).c0 = -x.c0 := rfl
@[simp] lemma K4.neg_c1 (x : K4) : (-x).c1 = -x.c1 := rfl
@[simp] lemma K4.neg_c2 (x : K4) : (-x).c2 = -x.c2 := rfl
@[simp] lemma K4.neg_c3 (x : K4) : (-x).c3 = -x.c3 := rfl

@[simp] lemma K4.sub_c0 (x y : K4) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] lemma K4.sub_c1 (x y : K4) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] lemma K4.sub_c2 (x y : K4) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] lemma K4.sub_c3 (x y : K4) : (x - y).c3 = x.c3 - y.c3 := rfl

@[simp] lemma K4.mul_c0 (x y : K4) :
    (x * y).c0 = x.c0 * y.c0 - 7 * x.c1 * y.c1 + 17 * x.c2 * y.c2 - 119 * x.c3 * y.c3 := rfl
@[simp] lemma K4.mul_c1 (x y : K4) :
    (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 + 17 * x.c2 * y.c3 + 17 * x.c3 * y.c2 := rfl
@[simp] lemma K4.mul_c2 (x y : K4) :
    (x * y).c2 = x.c0 * y.c2 - 7 * x.c1 * y.c3 + x.c2 * y.c0 - 7 * x.c3 * y.c1 := rfl
@[simp] lemma K4.mul_c3 (x y : K4) :
    (x * y).c3 = x.c0 * y.c3 + x.c1 * y.c2 + x.c2 * y.c1 + x.c3 * y.c0 := rfl

def K4.s1 (x : K4) : K4 := ⟨x.c0, -x.c1, x.c2, -x.c3⟩
def K4.s2 (x : K4) : K4 := ⟨x.c0, x.c1, -x.c2, -x.c3⟩
def K4.s12 (x : K4) : K4 := ⟨x.c0, -x.c1, -x.c2, x.c3⟩

def K4.normQ (x : K4) : ℚ :=
  (x.c0 ^ 2 + 7 * x.c1 ^ 2 + 17 * x.c2 ^ 2 + 119 * x.c3 ^ 2) ^ 2 -
    17 * (2 * x.c0 * x.c2 + 14 * x.c1 * x.c3) ^ 2

lemma sq_ne_seventeen_mul_sq (P Q : ℚ) (hP : P ≠ 0) : P ^ 2 ≠ 17 * Q ^ 2 := by
  intro heq
  by_cases hQ : Q = 0
  · rw [hQ] at heq; simp at heq; exact hP heq
  · let r : ℚ := P / Q
    have hr2 : r ^ 2 = 17 := by
      dsimp [r]
      rw [div_pow, heq]
      field_simp [hQ]
    have hnum : (r.num : ℚ) ^ 2 = 17 * (r.den : ℚ) ^ 2 := by
      have h1 := Rat.num_div_den r
      have h2 : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 17 := by rw [h1, hr2]
      have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
      rw [div_pow] at h2
      field_simp [hden] at h2
      linarith
    have hZ : r.num ^ 2 = 17 * (r.den : ℤ) ^ 2 := by exact_mod_cast hnum
    have hN : r.num.natAbs ^ 2 = 17 * r.den ^ 2 := by
      have h1 : ((r.num.natAbs ^ 2 : ℕ) : ℤ) = r.num ^ 2 := by
        rw [Nat.cast_pow, Int.natAbs_sq]
      have h2 : ((17 * r.den ^ 2 : ℕ) : ℤ) = 17 * (r.den : ℤ) ^ 2 := by push_cast; rfl
      exact Int.ofNat.inj (h1.trans (hZ.trans h2.symm))
    have hdvd1 : 17 ∣ r.num.natAbs ^ 2 := ⟨r.den ^ 2, hN⟩
    have hp17 : Nat.Prime 17 := by decide
    have hdvd2 : 17 ∣ r.num.natAbs := hp17.dvd_of_dvd_pow hdvd1
    obtain ⟨k, hk⟩ := hdvd2
    have hN2 : 17 * k ^ 2 = r.den ^ 2 := by
      rw [hk] at hN
      nlinarith
    have hdvd3 : 17 ∣ r.den ^ 2 := ⟨k ^ 2, hN2.symm⟩
    have hdvd4 : 17 ∣ r.den := hp17.dvd_of_dvd_pow hdvd3
    have hcop : Nat.Coprime r.num.natAbs r.den := r.reduced
    have h17_1 : 17 ∣ 1 := by
      rw [← hcop.gcd_eq_one]
      exact Nat.dvd_gcd (⟨k, hk⟩) hdvd4
    omega

lemma K4.normQ_ne_zero {x : K4} (hx : x ≠ 0) : K4.normQ x ≠ 0 := by
  dsimp [K4.normQ]
  have hPpos : 0 < x.c0 ^ 2 + 7 * x.c1 ^ 2 + 17 * x.c2 ^ 2 + 119 * x.c3 ^ 2 := by
    by_contra hle
    have h0 : x.c0 ^ 2 ≥ 0 := sq_nonneg _
    have h1 : x.c1 ^ 2 ≥ 0 := sq_nonneg _
    have h2 : x.c2 ^ 2 ≥ 0 := sq_nonneg _
    have h3 : x.c3 ^ 2 ≥ 0 := sq_nonneg _
    have hc0 : x.c0 = 0 := by nlinarith
    have hc1 : x.c1 = 0 := by nlinarith
    have hc2 : x.c2 = 0 := by nlinarith
    have hc3 : x.c3 = 0 := by nlinarith
    exact hx (K4.mk_ext hc0 hc1 hc2 hc3)
  intro hzero
  have heq : (x.c0 ^ 2 + 7 * x.c1 ^ 2 + 17 * x.c2 ^ 2 + 119 * x.c3 ^ 2) ^ 2 =
      17 * (2 * x.c0 * x.c2 + 14 * x.c1 * x.c3) ^ 2 := by linarith
  exact sq_ne_seventeen_mul_sq _ _ hPpos.ne' heq

def K4.invFun (x : K4) : K4 :=
  let q := (K4.normQ x)⁻¹
  let y := x.s1 * (x.s2 * x.s12)
  ⟨q * y.c0, q * y.c1, q * y.c2, q * y.c3⟩

instance : Inv K4 := ⟨K4.invFun⟩

instance instCommRingK4 : CommRing K4 where
  add_assoc x y z := by apply K4.mk_ext <;> (simp; ring)
  zero_add x := by apply K4.mk_ext <;> simp
  add_zero x := by apply K4.mk_ext <;> simp
  add_comm x y := by apply K4.mk_ext <;> (simp; ring)
  neg_add_cancel x := by apply K4.mk_ext <;> simp
  sub_eq_add_neg x y := by apply K4.mk_ext <;> (simp; ring)
  nsmul := nsmulRec
  zsmul := zsmulRec
  mul_assoc x y z := by apply K4.mk_ext <;> (simp; ring)
  one_mul x := by apply K4.mk_ext <;> simp
  mul_one x := by apply K4.mk_ext <;> simp
  mul_comm x y := by apply K4.mk_ext <;> (simp; ring)
  left_distrib x y z := by apply K4.mk_ext <;> (simp; ring)
  right_distrib x y z := by apply K4.mk_ext <;> (simp; ring)
  zero_mul x := by apply K4.mk_ext <;> simp
  mul_zero x := by apply K4.mk_ext <;> simp
  natCast n := ⟨n, 0, 0, 0⟩
  natCast_zero := by apply K4.mk_ext <;> simp
  natCast_succ n := by apply K4.mk_ext <;> (simp; try ring)
  intCast n := ⟨n, 0, 0, 0⟩
  intCast_ofNat _ := rfl
  intCast_negSucc n := by
    apply K4.mk_ext
    · change (Int.negSucc n : ℚ) = -((n + 1 : ℕ) : ℚ); push_cast; ring
    · change (0 : ℚ) = -(0 : ℚ); norm_num
    · change (0 : ℚ) = -(0 : ℚ); norm_num
    · change (0 : ℚ) = -(0 : ℚ); norm_num

instance instFieldK4 : Field K4 where
  exists_pair_ne := ⟨0, 1, by intro h; have := congrArg K4.c0 h; simp at this⟩
  mul_inv_cancel x hx := by
    have hN : K4.normQ x ≠ 0 := K4.normQ_ne_zero hx
    change x * K4.invFun x = 1
    apply K4.mk_ext
    · have h0 : (x * K4.invFun x).c0 = (K4.normQ x)⁻¹ * K4.normQ x := by
        simp only [K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
          K4.invFun, K4.s1, K4.s2, K4.s12, K4.normQ]
        ring
      rw [h0, inv_mul_cancel₀ hN]; rfl
    · simp only [K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3, K4.one_c1,
        K4.invFun, K4.s1, K4.s2, K4.s12]
      ring
    · simp only [K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3, K4.one_c2,
        K4.invFun, K4.s1, K4.s2, K4.s12]
      ring
    · simp only [K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3, K4.one_c3,
        K4.invFun, K4.s1, K4.s2, K4.s12]
      ring
  inv_zero := by
    change K4.invFun 0 = 0
    apply K4.mk_ext <;> (simp [K4.invFun, K4.s1, K4.s2, K4.s12, K4.normQ])
  nnqsmul := _
  qsmul := _

@[simp] lemma K4.natCast_c0 (n : ℕ) : (n : K4).c0 = n := rfl
@[simp] lemma K4.natCast_c1 (n : ℕ) : (n : K4).c1 = 0 := rfl
@[simp] lemma K4.natCast_c2 (n : ℕ) : (n : K4).c2 = 0 := rfl
@[simp] lemma K4.natCast_c3 (n : ℕ) : (n : K4).c3 = 0 := rfl

@[simp] lemma K4.intCast_c0 (n : ℤ) : (n : K4).c0 = n := rfl
@[simp] lemma K4.intCast_c1 (n : ℤ) : (n : K4).c1 = 0 := rfl
@[simp] lemma K4.intCast_c2 (n : ℤ) : (n : K4).c2 = 0 := rfl
@[simp] lemma K4.intCast_c3 (n : ℤ) : (n : K4).c3 = 0 := rfl

@[simp] lemma K4.ofNat_c0 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K4).c0 = n := rfl
@[simp] lemma K4.ofNat_c1 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K4).c1 = 0 := rfl
@[simp] lemma K4.ofNat_c2 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K4).c2 = 0 := rfl
@[simp] lemma K4.ofNat_c3 (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : K4).c3 = 0 := rfl

@[simp] lemma K4.two_c0 : (2 : K4).c0 = 2 := by
  have h : (2 : K4) = ((2 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c0 2
@[simp] lemma K4.two_c1 : (2 : K4).c1 = 0 := by
  have h : (2 : K4) = ((2 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c1 2
@[simp] lemma K4.two_c2 : (2 : K4).c2 = 0 := by
  have h : (2 : K4) = ((2 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c2 2
@[simp] lemma K4.two_c3 : (2 : K4).c3 = 0 := by
  have h : (2 : K4) = ((2 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c3 2

@[simp] lemma K4.four_c0 : (4 : K4).c0 = 4 := by
  have h : (4 : K4) = ((4 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c0 4
@[simp] lemma K4.four_c1 : (4 : K4).c1 = 0 := by
  have h : (4 : K4) = ((4 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c1 4
@[simp] lemma K4.four_c2 : (4 : K4).c2 = 0 := by
  have h : (4 : K4) = ((4 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c2 4
@[simp] lemma K4.four_c3 : (4 : K4).c3 = 0 := by
  have h : (4 : K4) = ((4 : ℕ) : K4) := by norm_num
  rw [h]; exact K4.natCast_c3 4

def ofRatHom : ℚ →+* K4 where
  toFun := K4.ofRat
  map_one' := rfl
  map_mul' _ _ := by apply K4.mk_ext <;> simp [K4.ofRat]
  map_zero' := rfl
  map_add' _ _ := by apply K4.mk_ext <;> simp [K4.ofRat]

@[simp] lemma ofRatHom_c0 (q : ℚ) : (ofRatHom q).c0 = q := rfl
@[simp] lemma ofRatHom_c1 (q : ℚ) : (ofRatHom q).c1 = 0 := rfl
@[simp] lemma ofRatHom_c2 (q : ℚ) : (ofRatHom q).c2 = 0 := rfl
@[simp] lemma ofRatHom_c3 (q : ℚ) : (ofRatHom q).c3 = 0 := rfl

lemma ofRatHom_eq_ratCast (q : ℚ) : ofRatHom q = (q : K4) := by
  simpa using map_ratCast ofRatHom q

instance instCharZeroK4 : CharZero K4 := by
  refine ⟨fun a b h => ?_⟩
  have h0 : (a : ℚ) = (b : ℚ) := congrArg K4.c0 h
  exact Nat.cast_injective h0

instance instNumberFieldK4 : NumberField K4 := by
  have hfin : Module.Finite ℚ K4 := by
    let e : K4 ≃ₗ[ℚ] (Fin 4 → ℚ) :=
      { toFun := fun x => ![x.c0, x.c1, x.c2, x.c3]
        invFun := fun f => ⟨f 0, f 1, f 2, f 3⟩
        left_inv := fun x => by cases x; rfl
        right_inv := fun f => by ext i; fin_cases i <;> rfl
        map_add' := fun x y => by ext i; fin_cases i <;> rfl
        map_smul' := fun q x => by
          ext i
          have hsmul : q • x = ofRatHom q * x := by
            rw [Rat.smul_def, ← ofRatHom_eq_ratCast]
          rw [hsmul]
          fin_cases i
          · change (ofRatHom q * x).c0 = q * x.c0
            simp only [K4.mul_c0, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3]; ring
          · change (ofRatHom q * x).c1 = q * x.c1
            simp only [K4.mul_c1, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3]; ring
          · change (ofRatHom q * x).c2 = q * x.c2
            simp only [K4.mul_c2, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3]; ring
          · change (ofRatHom q * x).c3 = q * x.c3
            simp only [K4.mul_c3, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3]; ring }
    exact Module.Finite.equiv e.symm
  exact { to_charZero := instCharZeroK4, to_finiteDimensional := hfin }

def s1Hom : K4 →+* K4 where
  toFun := K4.s1
  map_one' := by apply K4.mk_ext <;> simp [K4.s1]
  map_mul' _ _ := by apply K4.mk_ext <;> (simp [K4.s1]; try ring)
  map_zero' := by apply K4.mk_ext <;> simp [K4.s1]
  map_add' _ _ := by apply K4.mk_ext <;> (simp [K4.s1]; try ring)

def s2Hom : K4 →+* K4 where
  toFun := K4.s2
  map_one' := by apply K4.mk_ext <;> simp [K4.s2]
  map_mul' _ _ := by apply K4.mk_ext <;> (simp [K4.s2]; try ring)
  map_zero' := by apply K4.mk_ext <;> simp [K4.s2]
  map_add' _ _ := by apply K4.mk_ext <;> (simp [K4.s2]; try ring)

def s12Hom : K4 →+* K4 where
  toFun := K4.s12
  map_one' := by apply K4.mk_ext <;> simp [K4.s12]
  map_mul' _ _ := by apply K4.mk_ext <;> (simp [K4.s12]; try ring)
  map_zero' := by apply K4.mk_ext <;> simp [K4.s12]
  map_add' _ _ := by apply K4.mk_ext <;> (simp [K4.s12]; try ring)

@[simp] lemma s1Hom_c0 (x : K4) : (s1Hom x).c0 = x.c0 := rfl
@[simp] lemma s1Hom_c1 (x : K4) : (s1Hom x).c1 = -x.c1 := rfl
@[simp] lemma s1Hom_c2 (x : K4) : (s1Hom x).c2 = x.c2 := rfl
@[simp] lemma s1Hom_c3 (x : K4) : (s1Hom x).c3 = -x.c3 := rfl

@[simp] lemma s2Hom_c0 (x : K4) : (s2Hom x).c0 = x.c0 := rfl
@[simp] lemma s2Hom_c1 (x : K4) : (s2Hom x).c1 = x.c1 := rfl
@[simp] lemma s2Hom_c2 (x : K4) : (s2Hom x).c2 = -x.c2 := rfl
@[simp] lemma s2Hom_c3 (x : K4) : (s2Hom x).c3 = -x.c3 := rfl

@[simp] lemma s12Hom_c0 (x : K4) : (s12Hom x).c0 = x.c0 := rfl
@[simp] lemma s12Hom_c1 (x : K4) : (s12Hom x).c1 = -x.c1 := rfl
@[simp] lemma s12Hom_c2 (x : K4) : (s12Hom x).c2 = -x.c2 := rfl
@[simp] lemma s12Hom_c3 (x : K4) : (s12Hom x).c3 = x.c3 := rfl

lemma rat_isIntegral_iff_int (q : ℚ) (h : IsIntegral ℤ (ofRatHom q)) : ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨p, hp_monic, hp_eval⟩ := h
  have hq_eval : Polynomial.eval₂ (algebraMap ℤ ℚ) q p = 0 := by
    have hcomp : Polynomial.eval₂ (algebraMap ℤ K4) (ofRatHom q) p =
        ofRatHom (Polynomial.eval₂ (algebraMap ℤ ℚ) q p) := by
      rw [Polynomial.hom_eval₂]
      congr 1
    rw [hcomp] at hp_eval
    exact congrArg K4.c0 hp_eval
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), (p.coeff i : ℚ) * q ^ i = 0 := by
    have h1 := Polynomial.eval₂_eq_sum_range (f := algebraMap ℤ ℚ) (x := q) (p := p)
    rw [hq_eval] at h1
    simpa using h1.symm
  let n := p.natDegree
  have hmul : ∑ i ∈ Finset.range (n + 1), (p.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (n - i) = 0 := by
    have h1 : (q.den : ℚ) ^ n * (∑ i ∈ Finset.range (n + 1), (p.coeff i : ℚ) * q ^ i) = 0 := by
      rw [hsum, mul_zero]
    rw [Finset.mul_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (q.den : ℚ) ^ n = (q.den : ℚ) ^ (n - i) * (q.den : ℚ) ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hi_le]
    have hq_mul : (q.den : ℚ) ^ i * q ^ i = (q.num : ℚ) ^ i := by
      rw [← mul_pow, mul_comm, Rat.mul_den_eq_num]
    calc (p.coeff i : ℚ) * (q.num : ℚ) ^ i * (q.den : ℚ) ^ (n - i)
        = (p.coeff i : ℚ) * ((q.den : ℚ) ^ i * q ^ i) * (q.den : ℚ) ^ (n - i) := by rw [hq_mul]
      _ = ((q.den : ℚ) ^ (n - i) * (q.den : ℚ) ^ i) * ((p.coeff i : ℚ) * q ^ i) := by ring
      _ = (q.den : ℚ) ^ n * ((p.coeff i : ℚ) * q ^ i) := by rw [← hpow]
  have hZ : ∑ i ∈ Finset.range (n + 1), p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i) = 0 := by
    exact_mod_cast hmul
  rw [Finset.sum_range_succ, hp_monic.coeff_natDegree, one_mul, Nat.sub_self, pow_zero, mul_one] at hZ
  have hdvdZ : (q.den : ℤ) ∣ q.num ^ n := by
    have heq : q.num ^ n = -(∑ i ∈ Finset.range n, p.coeff i * q.num ^ i * (q.den : ℤ) ^ (n - i)) := by
      linarith
    rw [heq]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro i hi
    have hi_lt : i < n := Finset.mem_range.mp hi
    have hpos : 1 ≤ n - i := by omega
    have hpow : (q.den : ℤ) ^ (n - i) = (q.den : ℤ) * (q.den : ℤ) ^ (n - i - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hpow]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hdvdN : q.den ∣ q.num.natAbs ^ n := by
    have := Int.natAbs_dvd_natAbs.mpr hdvdZ
    simpa [Int.natAbs_pow] using this
  have hcop : Nat.Coprime (q.num.natAbs ^ n) q.den := q.reduced.pow_left n
  have hden1 : q.den = 1 := Nat.eq_one_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by
    simpa [mul_one] using hdvdN))
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  simp

lemma rat_of_mul_sq_int (m : ℕ) (hm : ∀ d : ℕ, d ^ 2 ∣ m → d = 1) (q : ℚ)
    (h : ∃ z : ℤ, (z : ℚ) = (m : ℚ) * q ^ 2) : ∃ z : ℤ, (z : ℚ) = q := by
  obtain ⟨z, hz⟩ := h
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : (z : ℚ) * (q.den : ℚ) ^ 2 = (m : ℚ) * (q.num : ℚ) ^ 2 := by
    rw [hz]
    have hq_mul : (q.den : ℚ) * q = (q.num : ℚ) := by
      have := Rat.mul_den_eq_num q
      linarith
    calc (m : ℚ) * q ^ 2 * (q.den : ℚ) ^ 2
        = (m : ℚ) * ((q.den : ℚ) * q) ^ 2 := by ring
      _ = (m : ℚ) * (q.num : ℚ) ^ 2 := by rw [hq_mul]
  have hZ : z * (q.den : ℤ) ^ 2 = (m : ℤ) * q.num ^ 2 := by exact_mod_cast h1
  have hN : z.natAbs * q.den ^ 2 = m * q.num.natAbs ^ 2 := by
    have h := congrArg Int.natAbs hZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  have hdvd : q.den ^ 2 ∣ m * q.num.natAbs ^ 2 := ⟨z.natAbs, by rw [← hN]; ring⟩
  have hcop : Nat.Coprime (q.den ^ 2) (q.num.natAbs ^ 2) := (q.reduced.symm.pow_left 2).pow_right 2
  have hdvd_m : q.den ^ 2 ∣ m := hcop.dvd_of_dvd_mul_right hdvd
  have hden1 : q.den = 1 := hm q.den hdvd_m
  refine ⟨q.num, ?_⟩
  rw [← Rat.num_div_den q, hden1]
  simp

lemma sqfree_7 (d : ℕ) (h : d ^ 2 ∣ 7) : d = 1 := by
  have hle : d ^ 2 ≤ 7 := Nat.le_of_dvd (by norm_num) h
  have hd : d ≤ 2 := by nlinarith
  interval_cases d <;> omega

lemma sqfree_17 (d : ℕ) (h : d ^ 2 ∣ 17) : d = 1 := by
  have hle : d ^ 2 ≤ 17 := Nat.le_of_dvd (by norm_num) h
  have hd : d ≤ 4 := by nlinarith
  interval_cases d <;> omega

lemma sqfree_119 (d : ℕ) (h : d ^ 2 ∣ 119) : d = 1 := by
  have hle : d ^ 2 ≤ 119 := Nat.le_of_dvd (by norm_num) h
  have hd : d ≤ 10 := by nlinarith
  interval_cases d <;> omega

def basisElem (p q r s : ℤ) : K4 :=
  ⟨p + (q : ℚ) / 2 + (r : ℚ) / 2 + (s : ℚ) / 4,
   (q : ℚ) / 2 + (s : ℚ) / 4,
   (r : ℚ) / 2 + (s : ℚ) / 4,
   (s : ℚ) / 4⟩

lemma basisElem_inj {p1 q1 r1 s1 p2 q2 r2 s2 : ℤ}
    (h : basisElem p1 q1 r1 s1 = basisElem p2 q2 r2 s2) :
    p1 = p2 ∧ q1 = q2 ∧ r1 = r2 ∧ s1 = s2 := by
  have h0 := congrArg K4.c0 h
  have h1 := congrArg K4.c1 h
  have h2 := congrArg K4.c2 h
  have h3 := congrArg K4.c3 h
  dsimp [basisElem] at h0 h1 h2 h3
  have hs : (s1 : ℚ) = (s2 : ℚ) := by linarith
  have hq : (q1 : ℚ) = (q2 : ℚ) := by linarith
  have hr : (r1 : ℚ) = (r2 : ℚ) := by linarith
  have hp : (p1 : ℚ) = (p2 : ℚ) := by linarith
  exact ⟨Int.cast_injective hp, Int.cast_injective hq, Int.cast_injective hr, Int.cast_injective hs⟩

lemma basisElem_add (p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) :
    basisElem p1 q1 r1 s1 + basisElem p2 q2 r2 s2 =
      basisElem (p1 + p2) (q1 + q2) (r1 + r2) (s1 + s2) := by
  apply K4.mk_ext <;> (simp [basisElem]; ring)

lemma basisElem_mul (p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) :
    basisElem p1 q1 r1 s1 * basisElem p2 q2 r2 s2 =
      basisElem
        (p1 * p2 - 2 * q1 * q2 + 4 * r1 * r2 - 8 * s1 * s2)
        (p1 * q2 + q1 * p2 + q1 * q2 + 4 * r1 * s2 + 4 * s1 * r2 + 4 * s1 * s2)
        (p1 * r2 + r1 * p2 + r1 * r2 - 2 * q1 * s2 - 2 * s1 * q2 - 2 * s1 * s2)
        (p1 * s2 + s1 * p2 + q1 * r2 + r1 * q2 + q1 * s2 + s1 * q2 + r1 * s2 + s1 * r2 + s1 * s2) := by
  apply K4.mk_ext <;> (simp [basisElem]; ring)

def alphaK : K4 := basisElem 0 1 0 0
def betaK : K4 := basisElem 0 0 1 0

lemma alphaK_isIntegral : IsIntegral ℤ alphaK := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X + Polynomial.C 2, ?_, ?_⟩
  · have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic := by
      rw [sub_eq_add_neg]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      simp
    apply Polynomial.Monic.add_of_left h1
    have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree = 2 := by
      rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 2
      · simp
    rw [hdeg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
    apply K4.mk_ext <;> (simp [sq, alphaK, basisElem]; try norm_num)

lemma betaK_isIntegral : IsIntegral ℤ betaK := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.X - Polynomial.C 4, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    have h1 : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).Monic := by
      rw [sub_eq_add_neg]
      apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
      simp
    apply Polynomial.Monic.add_of_left h1
    have hdeg : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).degree = 2 := by
      rw [sub_eq_add_neg, Polynomial.degree_add_eq_left_of_degree_lt]
      · exact Polynomial.degree_X_pow 2
      · simp
    rw [hdeg, Polynomial.degree_neg]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    apply K4.mk_ext <;> (simp [sq, betaK, basisElem]; try norm_num)

lemma basisElem_isIntegral (p q r s : ℤ) : IsIntegral ℤ (basisElem p q r s) := by
  have heq : basisElem p q r s =
      (p : K4) + (q : K4) * alphaK + (r : K4) * betaK + (s : K4) * (alphaK * betaK) := by
    apply K4.mk_ext <;> (simp [basisElem, alphaK, betaK]; ring)
  rw [heq]
  have hp : IsIntegral ℤ (p : K4) := isIntegral_intCast p
  have hq : IsIntegral ℤ (q : K4) := isIntegral_intCast q
  have hr : IsIntegral ℤ (r : K4) := isIntegral_intCast r
  have hs : IsIntegral ℤ (s : K4) := isIntegral_intCast s
  exact ((hp.add (hq.mul alphaK_isIntegral)).add (hr.mul betaK_isIntegral)).add
    (hs.mul (alphaK_isIntegral.mul betaK_isIntegral))

lemma isIntegral_map_ringHom (f : K4 →+* K4) {x : K4} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (f x) := by
  obtain ⟨p, hpm, hpe⟩ := hx
  refine ⟨p, hpm, ?_⟩
  have h1 : Polynomial.eval₂ (algebraMap ℤ K4) (f x) p =
      f (Polynomial.eval₂ (algebraMap ℤ K4) x p) := by
    rw [Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext_int _ _
  rw [h1, hpe, map_zero]

lemma isIntegral_iff_basisElem (x : K4) :
    IsIntegral ℤ x ↔ ∃ p q r s : ℤ, x = basisElem p q r s := by
  constructor
  · intro hx
    have hs1 : IsIntegral ℤ (s1Hom x) := isIntegral_map_ringHom s1Hom hx
    have hs2 : IsIntegral ℤ (s2Hom x) := isIntegral_map_ringHom s2Hom hx
    have hs12 : IsIntegral ℤ (s12Hom x) := isIntegral_map_ringHom s12Hom hx
    have hA_int : IsIntegral ℤ (ofRatHom (4 * x.c0)) := by
      have heq : ofRatHom (4 * x.c0) = x + s1Hom x + s2Hom x + s12Hom x := by
        apply K4.mk_ext <;>
          (simp only [ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3,
            s12Hom_c0, s12Hom_c1, s12Hom_c2, s12Hom_c3]; ring)
      rw [heq]
      exact ((hx.add hs1).add hs2).add hs12
    obtain ⟨A, hA⟩ := rat_isIntegral_iff_int _ hA_int
    have hB2_int : IsIntegral ℤ (ofRatHom (7 * (4 * x.c1) ^ 2)) := by
      have heq : ofRatHom (7 * (4 * x.c1) ^ 2) = -((x - s1Hom x + s2Hom x - s12Hom x) ^ 2) := by
        apply K4.mk_ext <;>
          (simp only [sq, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.sub_c0, K4.sub_c1, K4.sub_c2, K4.sub_c3,
            K4.neg_c0, K4.neg_c1, K4.neg_c2, K4.neg_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3,
            s12Hom_c0, s12Hom_c1, s12Hom_c2, s12Hom_c3]; ring)
      rw [heq]
      exact (((hx.sub hs1).add hs2).sub hs12).pow 2 |>.neg
    obtain ⟨B, hB⟩ := rat_of_mul_sq_int 7 sqfree_7 (4 * x.c1) (rat_isIntegral_iff_int _ hB2_int)
    have hC2_int : IsIntegral ℤ (ofRatHom (17 * (4 * x.c2) ^ 2)) := by
      have heq : ofRatHom (17 * (4 * x.c2) ^ 2) = (x + s1Hom x - s2Hom x - s12Hom x) ^ 2 := by
        apply K4.mk_ext <;>
          (simp only [sq, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.sub_c0, K4.sub_c1, K4.sub_c2, K4.sub_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3,
            s12Hom_c0, s12Hom_c1, s12Hom_c2, s12Hom_c3]; ring)
      rw [heq]
      exact (((hx.add hs1).sub hs2).sub hs12).pow 2
    obtain ⟨C, hC⟩ := rat_of_mul_sq_int 17 sqfree_17 (4 * x.c2) (rat_isIntegral_iff_int _ hC2_int)
    have hD2_int : IsIntegral ℤ (ofRatHom (119 * (4 * x.c3) ^ 2)) := by
      have heq : ofRatHom (119 * (4 * x.c3) ^ 2) = -((x - s1Hom x - s2Hom x + s12Hom x) ^ 2) := by
        apply K4.mk_ext <;>
          (simp only [sq, ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.sub_c0, K4.sub_c1, K4.sub_c2, K4.sub_c3,
            K4.neg_c0, K4.neg_c1, K4.neg_c2, K4.neg_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3,
            s12Hom_c0, s12Hom_c1, s12Hom_c2, s12Hom_c3]; ring)
      rw [heq]
      exact (((hx.sub hs1).sub hs2).add hs12).pow 2 |>.neg
    obtain ⟨D, hD⟩ := rat_of_mul_sq_int 119 sqfree_119 (4 * x.c3) (rat_isIntegral_iff_int _ hD2_int)
    have hAC_int : IsIntegral ℤ (ofRatHom (((A : ℚ) ^ 2 - 17 * (C : ℚ) ^ 2) / 4)) := by
      have heq : ofRatHom (((A : ℚ) ^ 2 - 17 * (C : ℚ) ^ 2) / 4) =
          (x + s1Hom x) * s2Hom (x + s1Hom x) := by
        rw [hA, hC]
        apply K4.mk_ext <;>
          (simp only [ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3]; ring)
      rw [heq]
      exact (hx.add hs1).mul (isIntegral_map_ringHom s2Hom (hx.add hs1))
    obtain ⟨kAC, hkAC⟩ := rat_isIntegral_iff_int _ hAC_int
    have hAB_int : IsIntegral ℤ (ofRatHom (((A : ℚ) ^ 2 + 7 * (B : ℚ) ^ 2) / 4)) := by
      have heq : ofRatHom (((A : ℚ) ^ 2 + 7 * (B : ℚ) ^ 2) / 4) =
          (x + s2Hom x) * s1Hom (x + s2Hom x) := by
        rw [hA, hB]
        apply K4.mk_ext <;>
          (simp only [ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s2Hom_c0, s2Hom_c1, s2Hom_c2, s2Hom_c3]; ring)
      rw [heq]
      exact (hx.add hs2).mul (isIntegral_map_ringHom s1Hom (hx.add hs2))
    obtain ⟨kAB, hkAB⟩ := rat_isIntegral_iff_int _ hAB_int
    have hAD_int : IsIntegral ℤ (ofRatHom (((A : ℚ) ^ 2 + 119 * (D : ℚ) ^ 2) / 4)) := by
      have heq : ofRatHom (((A : ℚ) ^ 2 + 119 * (D : ℚ) ^ 2) / 4) =
          (x + s12Hom x) * s1Hom (x + s12Hom x) := by
        rw [hA, hD]
        apply K4.mk_ext <;>
          (simp only [ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.add_c0, K4.add_c1, K4.add_c2, K4.add_c3,
            K4.mul_c0, K4.mul_c1, K4.mul_c2, K4.mul_c3,
            s1Hom_c0, s1Hom_c1, s1Hom_c2, s1Hom_c3,
            s12Hom_c0, s12Hom_c1, s12Hom_c2, s12Hom_c3]; ring)
      rw [heq]
      exact (hx.add hs12).mul (isIntegral_map_ringHom s1Hom (hx.add hs12))
    obtain ⟨kAD, hkAD⟩ := rat_isIntegral_iff_int _ hAD_int
    have hAC_Z : A ^ 2 - 17 * C ^ 2 = 4 * kAC := by
      have : ((A ^ 2 - 17 * C ^ 2 : ℤ) : ℚ) = ((4 * kAC : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective this
    have hAB_Z : A ^ 2 + 7 * B ^ 2 = 4 * kAB := by
      have : ((A ^ 2 + 7 * B ^ 2 : ℤ) : ℚ) = ((4 * kAB : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective this
    have hAD_Z : A ^ 2 + 119 * D ^ 2 = 4 * kAD := by
      have : ((A ^ 2 + 119 * D ^ 2 : ℤ) : ℚ) = ((4 * kAD : ℤ) : ℚ) := by push_cast; linarith
      exact Int.cast_injective this
    have hparity : ∀ u v : ℤ, (u ^ 2 - v ^ 2) % 2 = 0 → (u - v) % 2 = 0 := by
      intro u v h
      rcases Int.even_or_odd u with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
        rcases Int.even_or_odd v with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
        (ring_nf at h ⊢; omega)
    have hAB2 : (A - B) % 2 = 0 := hparity A B (by
      have : A ^ 2 - B ^ 2 = 4 * kAB - 8 * B ^ 2 := by linarith
      omega)
    have hAC2 : (A - C) % 2 = 0 := hparity A C (by
      have : A ^ 2 - C ^ 2 = 4 * kAC + 16 * C ^ 2 := by linarith
      omega)
    have hAD2 : (A - D) % 2 = 0 := hparity A D (by
      have : A ^ 2 - D ^ 2 = 4 * kAD - 120 * D ^ 2 := by linarith
      omega)
    let q : ℤ := (B - D) / 2
    let r : ℤ := (C - D) / 2
    have hq2 : 2 * q = B - D := by omega
    have hr2 : 2 * r = C - D := by omega
    have hz_int : IsIntegral ℤ (ofRatHom (((A : ℚ) - (B : ℚ) - (C : ℚ) + (D : ℚ)) / 4)) := by
      have heq : ofRatHom (((A : ℚ) - (B : ℚ) - (C : ℚ) + (D : ℚ)) / 4) =
          x - basisElem 0 q r D := by
        have hqQ : (q : ℚ) = ((B : ℚ) - (D : ℚ)) / 2 := by
          have : (2 * q : ℚ) = (B : ℚ) - (D : ℚ) := by exact_mod_cast hq2
          linarith
        have hrQ : (r : ℚ) = ((C : ℚ) - (D : ℚ)) / 2 := by
          have : (2 * r : ℚ) = (C : ℚ) - (D : ℚ) := by exact_mod_cast hr2
          linarith
        apply K4.mk_ext <;>
          (simp only [ofRatHom_c0, ofRatHom_c1, ofRatHom_c2, ofRatHom_c3,
            K4.sub_c0, K4.sub_c1, K4.sub_c2, K4.sub_c3, basisElem]; linarith)
      rw [heq]
      exact hx.sub (basisElem_isIntegral 0 q r D)
    obtain ⟨p, hp⟩ := rat_isIntegral_iff_int _ hz_int
    refine ⟨p, q, r, D, ?_⟩
    have hqQ : (q : ℚ) = ((B : ℚ) - (D : ℚ)) / 2 := by
      have : (2 * q : ℚ) = (B : ℚ) - (D : ℚ) := by exact_mod_cast hq2
      linarith
    have hrQ : (r : ℚ) = ((C : ℚ) - (D : ℚ)) / 2 := by
      have : (2 * r : ℚ) = (C : ℚ) - (D : ℚ) := by exact_mod_cast hr2
      linarith
    apply K4.mk_ext <;> (simp [basisElem]; linarith)
  · rintro ⟨p, q, r, s, rfl⟩
    exact basisElem_isIntegral p q r s

def phiCoords (p q r s : ℤ) : Fin 4 → ZMod 2 :=
  ![(p : ZMod 2), ((p + q : ℤ) : ZMod 2), ((p + r : ℤ) : ZMod 2), ((p + q + r + s : ℤ) : ZMod 2)]

lemma phiCoords_add (p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) :
    phiCoords (p1 + p2) (q1 + q2) (r1 + r2) (s1 + s2) =
      phiCoords p1 q1 r1 s1 + phiCoords p2 q2 r2 s2 := by
  ext i
  fin_cases i <;> (simp [phiCoords]; try ring)

lemma phiCoords_mul (p1 q1 r1 s1 p2 q2 r2 s2 : ℤ) :
    phiCoords
        (p1 * p2 - 2 * q1 * q2 + 4 * r1 * r2 - 8 * s1 * s2)
        (p1 * q2 + q1 * p2 + q1 * q2 + 4 * r1 * s2 + 4 * s1 * r2 + 4 * s1 * s2)
        (p1 * r2 + r1 * p2 + r1 * r2 - 2 * q1 * s2 - 2 * s1 * q2 - 2 * s1 * s2)
        (p1 * s2 + s1 * p2 + q1 * r2 + r1 * q2 + q1 * s2 + s1 * q2 + r1 * s2 + s1 * r2 + s1 * s2) =
      phiCoords p1 q1 r1 s1 * phiCoords p2 q2 r2 s2 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  have h4 : (4 : ZMod 2) = 0 := by decide
  have h8 : (8 : ZMod 2) = 0 := by decide
  ext i
  fin_cases i <;> (simp [phiCoords, h2, h4, h8]; try ring)

def InW (w : Fin 4 → ZMod 2) : Prop :=
  w 0 + w 1 + w 2 = 0 ∧ w 3 = w 2

def InDelta (w : Fin 4 → ZMod 2) : Prop :=
  w 1 = w 0 ∧ w 2 = w 0 ∧ w 3 = w 0

lemma InW_mul_not_all_one {w v : Fin 4 → ZMod 2} (hw : InW w) (hd : InDelta (w * v)) :
    w * v = 0 := by
  obtain ⟨hsum, h32⟩ := hw
  obtain ⟨h1, h2, h3⟩ := hd
  have h012 : ∀ a b c : ZMod 2, a + b + c = 0 → a = 0 ∨ b = 0 ∨ c = 0 := by decide
  rcases h012 (w 0) (w 1) (w 2) hsum with h | h | h
  · have hz : (w * v) 0 = 0 := by simp [h]
    ext i; fin_cases i <;> simp [h1, h2, h3, hz]
  · have hz : (w * v) 1 = 0 := by simp [h]
    have hz0 : (w * v) 0 = 0 := by rw [← h1, hz]
    ext i; fin_cases i <;> simp [h1, h2, h3, hz0]
  · have hz : (w * v) 2 = 0 := by simp [h]
    have hz0 : (w * v) 0 = 0 := by rw [← h2, hz]
    ext i; fin_cases i <;> simp [h1, h2, h3, hz0]

lemma phiCoords_zero_iff (p q r s : ℤ) :
    phiCoords p q r s = 0 ↔
      ∃ p' q' r' s' : ℤ, p = 2 * p' ∧ q = 2 * q' ∧ r = 2 * r' ∧ s = 2 * s' := by
  constructor
  · intro h
    have h0 : ((p : ℤ) : ZMod 2) = 0 := congrFun h 0
    have h1 : ((p + q : ℤ) : ZMod 2) = 0 := congrFun h 1
    have h2 : ((p + r : ℤ) : ZMod 2) = 0 := congrFun h 2
    have h3 : ((p + q + r + s : ℤ) : ZMod 2) = 0 := congrFun h 3
    have hd0 : (2 : ℤ) ∣ p := (ZMod.intCast_zmod_eq_zero_iff_dvd p 2).mp h0
    have hd1 : (2 : ℤ) ∣ p + q := (ZMod.intCast_zmod_eq_zero_iff_dvd (p + q) 2).mp h1
    have hd2 : (2 : ℤ) ∣ p + r := (ZMod.intCast_zmod_eq_zero_iff_dvd (p + r) 2).mp h2
    have hd3 : (2 : ℤ) ∣ p + q + r + s := (ZMod.intCast_zmod_eq_zero_iff_dvd (p + q + r + s) 2).mp h3
    obtain ⟨p', hp'⟩ := hd0
    obtain ⟨a1, ha1⟩ := hd1
    obtain ⟨a2, ha2⟩ := hd2
    obtain ⟨a3, ha3⟩ := hd3
    exact ⟨p', a1 - p', a2 - p', a3 - a1 - a2 + p', by omega, by omega, by omega, by omega⟩
  · rintro ⟨p', q', r', s', rfl, rfl, rfl, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    ext i; fin_cases i <;> simp [phiCoords, h2]

lemma phiCoords_inDelta_iff (p q r s : ℤ) :
    InDelta (phiCoords p q r s) ↔ ∃ q' r' s' : ℤ, q = 2 * q' ∧ r = 2 * r' ∧ s = 2 * s' := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hq0 : ((q : ℤ) : ZMod 2) = 0 := by
      have : (p : ZMod 2) + (q : ZMod 2) = (p : ZMod 2) := by simpa [phiCoords] using h1
      simpa using this
    have hr0 : ((r : ℤ) : ZMod 2) = 0 := by
      have : (p : ZMod 2) + (r : ZMod 2) = (p : ZMod 2) := by simpa [phiCoords] using h2
      simpa using this
    have hs0 : ((s : ℤ) : ZMod 2) = 0 := by
      have : (p : ZMod 2) + (q : ZMod 2) + (r : ZMod 2) + (s : ZMod 2) = (p : ZMod 2) := by
        simpa [phiCoords] using h3
      rw [hq0, hr0] at this
      simpa using this
    obtain ⟨q', hq'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp hq0
    obtain ⟨r', hr'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd r 2).mp hr0
    obtain ⟨s', hs'⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd s 2).mp hs0
    exact ⟨q', r', s', hq', hr', hs'⟩
  · rintro ⟨q', r', s', rfl, rfl, rfl⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    refine ⟨?_, ?_, ?_⟩ <;> simp [phiCoords, h2]

def O_order : Subalgebra ℤ K4 where
  carrier := {x | ∃ p q r s : ℤ, x = basisElem p (2 * q) (2 * r) (2 * s)}
  mul_mem' := by
    rintro _ _ ⟨p1, q1, r1, s1, rfl⟩ ⟨p2, q2, r2, s2, rfl⟩
    rw [basisElem_mul]
    refine ⟨p1 * p2 - 2 * (2 * q1) * (2 * q2) + 4 * (2 * r1) * (2 * r2) - 8 * (2 * s1) * (2 * s2),
      p1 * q2 + q1 * p2 + 2 * q1 * q2 + 8 * r1 * s2 + 8 * s1 * r2 + 8 * s1 * s2,
      p1 * r2 + r1 * p2 + 2 * r1 * r2 - 4 * q1 * s2 - 4 * s1 * q2 - 4 * s1 * s2,
      p1 * s2 + s1 * p2 + 2 * q1 * r2 + 2 * r1 * q2 + 2 * q1 * s2 + 2 * s1 * q2 +
        2 * r1 * s2 + 2 * s1 * r2 + 2 * s1 * s2, ?_⟩
    congr 1 <;> ring
  one_mem' := ⟨1, 0, 0, 0, by apply K4.mk_ext <;> (simp [basisElem])⟩
  add_mem' := by
    rintro _ _ ⟨p1, q1, r1, s1, rfl⟩ ⟨p2, q2, r2, s2, rfl⟩
    rw [basisElem_add]
    exact ⟨p1 + p2, q1 + q2, r1 + r2, s1 + s2, by congr 1 <;> ring⟩
  zero_mem' := ⟨0, 0, 0, 0, by apply K4.mk_ext <;> (simp [basisElem])⟩
  algebraMap_mem' z := ⟨z, 0, 0, 0, by apply K4.mk_ext <;> (simp [basisElem])⟩

lemma O_order_integral : ∀ x ∈ O_order, IsIntegral ℤ x := by
  rintro x ⟨p, q, r, s, rfl⟩
  exact basisElem_isIntegral p (2 * q) (2 * r) (2 * s)

lemma O_order_index : ∃ n : ℕ, 0 < n ∧ ∀ x : 𝓞 K4, (n : K4) * (x : K4) ∈ O_order := by
  refine ⟨2, by norm_num, fun x => ?_⟩
  obtain ⟨p, q, r, s, hx⟩ := (isIntegral_iff_basisElem x.1).mp x.2
  refine ⟨2 * p, q, r, s, ?_⟩
  change (2 : K4) * x.1 = _
  rw [hx]
  apply K4.mk_ext <;> (simp [basisElem]; ring)

def A_ideal : Submodule O_order K4 where
  carrier := {x | ∃ p q r s : ℤ, InW (phiCoords p q r s) ∧ x = (2 : K4) * basisElem p q r s}
  add_mem' := by
    rintro _ _ ⟨p1, q1, r1, s1, hw1, rfl⟩ ⟨p2, q2, r2, s2, hw2, rfl⟩
    refine ⟨p1 + p2, q1 + q2, r1 + r2, s1 + s2, ?_, ?_⟩
    · rw [phiCoords_add]
      refine ⟨?_, ?_⟩
      · change (phiCoords p1 q1 r1 s1 0 + phiCoords p2 q2 r2 s2 0) +
            (phiCoords p1 q1 r1 s1 1 + phiCoords p2 q2 r2 s2 1) +
            (phiCoords p1 q1 r1 s1 2 + phiCoords p2 q2 r2 s2 2) = 0
        have h1 := hw1.1; have h2 := hw2.1
        calc _ = (phiCoords p1 q1 r1 s1 0 + phiCoords p1 q1 r1 s1 1 + phiCoords p1 q1 r1 s1 2) +
                 (phiCoords p2 q2 r2 s2 0 + phiCoords p2 q2 r2 s2 1 + phiCoords p2 q2 r2 s2 2) := by ring
          _ = 0 + 0 := by rw [h1, h2]
          _ = 0 := add_zero 0
      · change phiCoords p1 q1 r1 s1 3 + phiCoords p2 q2 r2 s2 3 =
            phiCoords p1 q1 r1 s1 2 + phiCoords p2 q2 r2 s2 2
        rw [hw1.2, hw2.2]
    · rw [← mul_add, basisElem_add]
  zero_mem' := ⟨0, 0, 0, 0, ⟨by simp [phiCoords], by simp [phiCoords]⟩, by
    apply K4.mk_ext <;> (simp [basisElem])⟩
  smul_mem' := by
    rintro ⟨o, p1, q1, r1, s1, ho⟩ _ ⟨p2, q2, r2, s2, hw2, rfl⟩
    change o * ((2 : K4) * basisElem p2 q2 r2 s2) ∈ _
    rw [ho, show basisElem p1 (2 * q1) (2 * r1) (2 * s1) * ((2 : K4) * basisElem p2 q2 r2 s2) =
      (2 : K4) * (basisElem p1 (2 * q1) (2 * r1) (2 * s1) * basisElem p2 q2 r2 s2) by ring]
    rw [basisElem_mul]
    refine ⟨_, _, _, _, ?_, rfl⟩
    rw [phiCoords_mul]
    have hD : InDelta (phiCoords p1 (2 * q1) (2 * r1) (2 * s1)) :=
      (phiCoords_inDelta_iff _ _ _ _).mpr ⟨q1, r1, s1, rfl, rfl, rfl⟩
    set w1 := phiCoords p1 (2 * q1) (2 * r1) (2 * s1)
    set w2 := phiCoords p2 q2 r2 s2
    refine ⟨?_, ?_⟩
    · change w1 0 * w2 0 + w1 1 * w2 1 + w1 2 * w2 2 = 0
      rw [hD.1, hD.2.1, ← mul_add, ← mul_add, hw2.1, mul_zero]
    · change w1 3 * w2 3 = w1 2 * w2 2
      rw [hD.2.2, hD.2.1, hw2.2]

lemma A_ideal_sub_O : ∀ x ∈ A_ideal, x ∈ O_order := by
  rintro x ⟨p, q, r, s, _, rfl⟩
  refine ⟨2 * p, q, r, s, ?_⟩
  apply K4.mk_ext <;> (simp [basisElem]; ring)

def x1K : K4 := basisElem 1 0 (-1) 0
def x2K : K4 := basisElem 1 (-1) 0 1

lemma two_x1_mem_A : (2 : K4) * x1K ∈ A_ideal :=
  ⟨1, 0, -1, 0, ⟨by decide, by decide⟩, rfl⟩

lemma two_x2_mem_A : (2 : K4) * x2K ∈ A_ideal :=
  ⟨1, -1, 0, 1, ⟨by decide, by decide⟩, rfl⟩

lemma four_mem_A : (4 : K4) ∈ A_ideal :=
  ⟨2, 0, 0, 0, ⟨by decide, by decide⟩, by apply K4.mk_ext <;> (simp [basisElem]; try norm_num)⟩

lemma one_combo : (1 : K4) = x1K + betaK * x2K + (-(2 : K4) * alphaK) * 2 := by
  apply K4.mk_ext <;> (simp [x1K, x2K, alphaK, betaK, basisElem]; try norm_num)

lemma A_ideal_proper : ∀ x : K4, x ∈ O_order ↔ ∀ a ∈ A_ideal, x * a ∈ A_ideal := by
  intro x
  constructor
  · intro hx a ha
    exact A_ideal.smul_mem ⟨x, hx⟩ ha
  · intro hxa
    have h1 : x * ((2 : K4) * x1K) ∈ A_ideal := hxa _ two_x1_mem_A
    have h2 : x * ((2 : K4) * x2K) ∈ A_ideal := hxa _ two_x2_mem_A
    have h4 : x * (4 : K4) ∈ A_ideal := hxa _ four_mem_A
    obtain ⟨p1, q1, r1, s1, _, he1⟩ := h1
    obtain ⟨p2, q2, r2, s2, _, he2⟩ := h2
    obtain ⟨p4, q4, r4, s4, _, he4⟩ := h4
    have h2ne : (2 : K4) ≠ 0 := by intro h; have := congrArg K4.c0 h; simp at this
    have hx1_eq : x * x1K = basisElem p1 q1 r1 s1 :=
      mul_left_cancel₀ h2ne (by linear_combination he1)
    have hx2_eq : x * x2K = basisElem p2 q2 r2 s2 :=
      mul_left_cancel₀ h2ne (by linear_combination he2)
    have h2x_eq : x * 2 = basisElem p4 q4 r4 s4 :=
      mul_left_cancel₀ h2ne (by linear_combination he4)
    have hx_int : IsIntegral ℤ x := by
      have hx_eq : x = x * x1K + betaK * (x * x2K) + (-(2 : K4) * alphaK) * (x * 2) := by
        calc x = x * 1 := (mul_one x).symm
          _ = x * (x1K + betaK * x2K + (-(2 : K4) * alphaK) * 2) := by rw [one_combo]
          _ = _ := by ring
      rw [hx_eq, hx1_eq, hx2_eq, h2x_eq]
      have hm2 : IsIntegral ℤ (-(2 : K4)) := (isIntegral_natCast (R := ℤ) (a := 2)).neg
      exact ((basisElem_isIntegral _ _ _ _).add
        (betaK_isIntegral.mul (basisElem_isIntegral _ _ _ _))).add
        ((hm2.mul alphaK_isIntegral).mul (basisElem_isIntegral _ _ _ _))
    obtain ⟨p, q, r, s, rfl⟩ := (isIntegral_iff_basisElem x).mp hx_int
    have hw1 : InW (phiCoords p q r s * phiCoords 1 0 (-1) 0) := by
      have ha1 := hxa _ two_x1_mem_A
      obtain ⟨pa, qa, ra, sa, hwa, hea⟩ := ha1
      have hmul : basisElem p q r s * x1K = basisElem pa qa ra sa :=
        mul_left_cancel₀ h2ne (by linear_combination hea)
      dsimp [x1K] at hmul
      rw [basisElem_mul] at hmul
      obtain ⟨hp, hq, hr, hs⟩ := basisElem_inj hmul
      rw [← phiCoords_mul, hp, hq, hr, hs]
      exact hwa
    have hw2 : InW (phiCoords p q r s * phiCoords 1 (-1) 0 1) := by
      have ha2 := hxa _ two_x2_mem_A
      obtain ⟨pa, qa, ra, sa, hwa, hea⟩ := ha2
      have hmul : basisElem p q r s * x2K = basisElem pa qa ra sa :=
        mul_left_cancel₀ h2ne (by linear_combination hea)
      dsimp [x2K] at hmul
      rw [basisElem_mul] at hmul
      obtain ⟨hp, hq, hr, hs⟩ := basisElem_inj hmul
      rw [← phiCoords_mul, hp, hq, hr, hs]
      exact hwa
    have hD : InDelta (phiCoords p q r s) := by
      have hcheck : ∀ w : Fin 4 → ZMod 2,
          InW (w * phiCoords 1 0 (-1) 0) →
          InW (w * phiCoords 1 (-1) 0 1) →
          InDelta w := by
        intro w hA1 hA2
        have e1 : phiCoords 1 0 (-1) 0 = ![1, 1, 0, 0] := by
          ext i; fin_cases i <;> decide
        have e2 : phiCoords 1 (-1) 0 1 = ![1, 0, 1, 1] := by
          ext i; fin_cases i <;> decide
        rw [e1] at hA1
        rw [e2] at hA2
        have h01 : w 0 + w 1 = 0 := by simpa [InW] using hA1.1
        have h02 : w 0 + w 2 = 0 := by simpa [InW] using hA2.1
        have h32 : w 3 = w 2 := by simpa [InW] using hA2.2
        have hadd : ∀ a b : ZMod 2, a + b = 0 → b = a := by decide
        exact ⟨hadd _ _ h01, hadd _ _ h02, h32.trans (hadd _ _ h02)⟩
      exact hcheck _ hw1 hw2
    obtain ⟨q', r', s', rfl, rfl, rfl⟩ := (phiCoords_inDelta_iff p q r s).mp hD
    exact ⟨p, q', r', s', rfl⟩

lemma two_mem_span_A : (2 : K4) ∈ Submodule.span (𝓞 K4) (A_ideal : Set K4) := by
  have hx1 : (2 : K4) * x1K ∈ Submodule.span (𝓞 K4) (A_ideal : Set K4) :=
    Submodule.subset_span two_x1_mem_A
  have hx2 : (2 : K4) * x2K ∈ Submodule.span (𝓞 K4) (A_ideal : Set K4) :=
    Submodule.subset_span two_x2_mem_A
  have h4 : (4 : K4) ∈ Submodule.span (𝓞 K4) (A_ideal : Set K4) :=
    Submodule.subset_span four_mem_A
  let bO : 𝓞 K4 := ⟨betaK, betaK_isIntegral⟩
  let cO : 𝓞 K4 := ⟨-(2 : K4) * alphaK,
    ((isIntegral_natCast (R := ℤ) (a := 2)).neg).mul alphaK_isIntegral⟩
  have hcomb : (2 : K4) = (2 : K4) * x1K + bO • ((2 : K4) * x2K) + cO • (4 : K4) := by
    change (2 : K4) = (2 : K4) * x1K + betaK * ((2 : K4) * x2K) + (-(2 : K4) * alphaK) * (4 : K4)
    calc (2 : K4) = (2 : K4) * 1 := (mul_one _).symm
      _ = (2 : K4) * (x1K + betaK * x2K + (-(2 : K4) * alphaK) * 2) := by rw [one_combo]
      _ = _ := by ring
  rw [hcomb]
  exact Submodule.add_mem _ (Submodule.add_mem _ hx1 (Submodule.smul_mem _ bO hx2))
    (Submodule.smul_mem _ cO h4)

lemma no_invertible_subideal :
    ¬ ∃ I : Submodule O_order K4, IsUnit I ∧ I ≤ A_ideal ∧
      Submodule.span (𝓞 K4) (I : Set K4) = Submodule.span (𝓞 K4) (A_ideal : Set K4) := by
  rintro ⟨I, hIunit, hIA, hspan⟩
  obtain ⟨u, hu⟩ := hIunit
  let J : Submodule O_order K4 := ↑u⁻¹
  have hIJ : I * J = 1 := by
    rw [← hu]
    exact u.mul_inv
  have h2_mem_I : (2 : K4) ∈ Submodule.span (𝓞 K4) (I : Set K4) := by
    rw [hspan]
    exact two_mem_span_A
  have hJ_int : ∀ y ∈ J, IsIntegral ℤ ((2 : K4) * y) := by
    intro y hy
    have hmul_mem : ∀ z ∈ Submodule.span (𝓞 K4) (I : Set K4), IsIntegral ℤ (z * y) := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem a ha =>
        have hay : a * y ∈ (1 : Submodule O_order K4) := by
          rw [← hIJ]
          exact Submodule.mul_mem_mul ha hy
        rw [Submodule.mem_one] at hay
        obtain ⟨o, ho⟩ := hay
        rw [← ho]
        exact O_order_integral o.1 o.2
      | zero => rw [zero_mul]; exact isIntegral_zero
      | add a b _ _ iha ihb => rw [add_mul]; exact iha.add ihb
      | smul c a _ iha =>
        change (c.1 * a) * y |> IsIntegral ℤ
        rw [mul_assoc]
        exact c.2.mul iha
    exact hmul_mem 2 h2_mem_I
  let twoOK : Submodule O_order K4 :=
    { carrier := {z | ∃ p q r s : ℤ, z = (2 : K4) * basisElem p q r s}
      add_mem' := by
        rintro _ _ ⟨p1, q1, r1, s1, rfl⟩ ⟨p2, q2, r2, s2, rfl⟩
        exact ⟨p1 + p2, q1 + q2, r1 + r2, s1 + s2, by rw [← mul_add, basisElem_add]⟩
      zero_mem' := ⟨0, 0, 0, 0, by apply K4.mk_ext <;> (simp [basisElem])⟩
      smul_mem' := by
        rintro ⟨o, p1, q1, r1, s1, ho⟩ _ ⟨p2, q2, r2, s2, rfl⟩
        change o * ((2 : K4) * basisElem p2 q2 r2 s2) ∈ _
        rw [ho, show basisElem p1 (2 * q1) (2 * r1) (2 * s1) * ((2 : K4) * basisElem p2 q2 r2 s2) =
          (2 : K4) * (basisElem p1 (2 * q1) (2 * r1) (2 * s1) * basisElem p2 q2 r2 s2) by ring]
        rw [basisElem_mul]
        exact ⟨_, _, _, _, rfl⟩ }
  have hIJ_le : I * J ≤ twoOK := by
    rw [Submodule.mul_le]
    intro a ha y hy
    obtain ⟨p1, q1, r1, s1, hw1, ha_eq⟩ := hIA ha
    obtain ⟨p2, q2, r2, s2, hy_eq⟩ := (isIntegral_iff_basisElem ((2 : K4) * y)).mp (hJ_int y hy)
    have hay_eq : a * y = basisElem p1 q1 r1 s1 * basisElem p2 q2 r2 s2 := by
      rw [ha_eq]
      calc (2 : K4) * basisElem p1 q1 r1 s1 * y
          = basisElem p1 q1 r1 s1 * ((2 : K4) * y) := by ring
        _ = basisElem p1 q1 r1 s1 * basisElem p2 q2 r2 s2 := by rw [hy_eq]
    have hay_O : a * y ∈ O_order := by
      have hay1 : a * y ∈ (1 : Submodule O_order K4) := by
        rw [← hIJ]
        exact Submodule.mul_mem_mul ha hy
      rw [Submodule.mem_one] at hay1
      obtain ⟨o, ho⟩ := hay1
      rw [← ho]
      exact o.2
    obtain ⟨po, qo, ro, so, hay_o⟩ := hay_O
    rw [hay_eq, basisElem_mul] at hay_o
    obtain ⟨hp, hq, hr, hs⟩ := basisElem_inj hay_o
    have hD : InDelta (phiCoords p1 q1 r1 s1 * phiCoords p2 q2 r2 s2) := by
      rw [← phiCoords_mul, hp, hq, hr, hs]
      exact (phiCoords_inDelta_iff _ _ _ _).mpr ⟨qo, ro, so, rfl, rfl, rfl⟩
    have hzero : phiCoords p1 q1 r1 s1 * phiCoords p2 q2 r2 s2 = 0 :=
      InW_mul_not_all_one hw1 hD
    rw [← phiCoords_mul, hp, hq, hr, hs] at hzero
    obtain ⟨p', q', r', s', hp', hq', hr', hs'⟩ := (phiCoords_zero_iff _ _ _ _).mp hzero
    refine ⟨p', q', r', s', ?_⟩
    rw [hay_eq, basisElem_mul, hp, hq, hr, hs, hp', hq', hr', hs']
    apply K4.mk_ext <;> (simp [basisElem]; ring)
  have h1_mem : (1 : K4) ∈ twoOK := hIJ_le (hIJ.symm ▸ Submodule.one_le.mp le_rfl)
  obtain ⟨p, q, r, s, h1_eq⟩ := h1_mem
  have h1_c0 := congrArg K4.c0 h1_eq
  have h1_c1 := congrArg K4.c1 h1_eq
  have h1_c2 := congrArg K4.c2 h1_eq
  have h1_c3 := congrArg K4.c3 h1_eq
  simp [basisElem] at h1_c0 h1_c1 h1_c2 h1_c3
  rw [h1_c3] at h1_c0 h1_c1 h1_c2
  simp at h1_c0 h1_c1 h1_c2
  rw [h1_c1, h1_c2] at h1_c0
  simp at h1_c0
  have hp2 : (2 : ℚ) * (p : ℚ) = 1 := by linarith
  have hpZ : (2 : ℤ) * p = 1 := by exact_mod_cast hp2
  omega

theorem main_disproof :
    ¬ (∀ (K : Type) [Field K] [NumberField K] (O : Subalgebra ℤ K),
        (∀ x ∈ O, IsIntegral ℤ x) →
        (∃ n : ℕ, 0 < n ∧ ∀ x : 𝓞 K, (n : K) * (x : K) ∈ O) →
        ∀ A : Submodule O K, (∀ x ∈ A, x ∈ O) →
          (∀ x : K, x ∈ O ↔ ∀ a ∈ A, x * a ∈ A) →
            ∃ I : Submodule O K, IsUnit I ∧ I ≤ A ∧
              Submodule.span (𝓞 K) (I : Set K) = Submodule.span (𝓞 K) (A : Set K)) := by
  intro hmain
  have h := hmain K4 O_order O_order_integral O_order_index A_ideal A_ideal_sub_O A_ideal_proper
  exact no_invertible_subideal h

end Mo311941Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_311941.main) :=
  Mo311941Proof.main_disproof
