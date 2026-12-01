import OMAStatements.S_mo_196244

-- Proof of MathOverflow 196244 against waiting PR 121137 (mod 9 = 6, verified faithful).
-- Counterexample on X = ULift (Option (Nat x Fin 4)), a sequence of 4-point circles C_k
-- converging to none, with pointwise-function sheaves R and F valued in (Int -> ZMod 2).
-- Around each C_k, R imposes the shift automorphism sigma f m = f (m + 1) on one leg,
-- forcing R(C_k) = constants (card 2), whereas F vanishes at vertex 1 so F(C_k) = (Int -> ZMod 2)
-- (infinite), while F is locally generated everywhere by a single global section s0.

open CategoryTheory Opposite TopologicalSpace
open scoped BigOperators

namespace Mo196244Proof

open OMA.S_mo_196244

universe u

abbrev Val := ℤ → ZMod 2

def shift : Val →+* Val where
  toFun f m := f (m + 1)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma eq_const_of_shift_eq {f : Val} (hf : shift f = f) : ∀ m : ℤ, f m = f 0 := by
  have hstep : ∀ k : ℤ, f (k + 1) = f k := fun k => congrFun hf k
  have hpos : ∀ n : ℕ, f (n : ℤ) = f 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.cast_succ, hstep, ih]
  have hneg : ∀ n : ℕ, f (-(n : ℤ)) = f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : f (-(n + 1 : ℕ) + 1) = f (-(n + 1 : ℕ)) := hstep _
      have h2 : (-(n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      rw [h2] at h1
      rw [← h1, ih]
  intro m
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · exact hpos n
  · exact hneg n

abbrev XType : Type u := ULift.{u} (Option (ℕ × Fin 4))

def ptNone : XType.{u} := ULift.up none
def pt (k : ℕ) (i : Fin 4) : XType.{u} := ULift.up (some (k, i))

lemma pt_ne_ptNone (k : ℕ) (i : Fin 4) : pt.{u} k i ≠ ptNone.{u} := by
  intro h
  have := congrArg ULift.down h
  simp [pt, ptNone] at this

lemma pt_inj {k1 k2 : ℕ} {i1 i2 : Fin 4} (h : pt.{u} k1 i1 = pt.{u} k2 i2) :
    k1 = k2 ∧ i1 = i2 := by
  have h1 := congrArg ULift.down h
  simp [pt] at h1
  exact h1

def XIsOpen (U : Set XType.{u}) : Prop :=
  (∀ k, pt k 2 ∈ U → pt k 0 ∈ U ∧ pt k 1 ∈ U) ∧
  (∀ k, pt k 3 ∈ U → pt k 0 ∈ U ∧ pt k 1 ∈ U) ∧
  (ptNone ∈ U → ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin 4, pt k i ∈ U)

instance instTopXType : TopologicalSpace XType.{u} where
  IsOpen := XIsOpen.{u}
  isOpen_univ := ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩,
    fun _ => ⟨0, fun _ _ _ => trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun k h => ⟨⟨(hs.1 k h.1).1, (ht.1 k h.2).1⟩, ⟨(hs.1 k h.1).2, (ht.1 k h.2).2⟩⟩,
      fun k h => ⟨⟨(hs.2.1 k h.1).1, (ht.2.1 k h.2).1⟩, ⟨(hs.2.1 k h.1).2, (ht.2.1 k h.2).2⟩⟩, ?_⟩
    intro h
    obtain ⟨N1, hN1⟩ := hs.2.2 h.1
    obtain ⟨N2, hN2⟩ := ht.2.2 h.2
    exact ⟨max N1 N2, fun k hk i => ⟨hN1 k (le_trans (le_max_left _ _) hk) i,
      hN2 k (le_trans (le_max_right _ _) hk) i⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_, ?_⟩
    · intro k ⟨s, hs, hk⟩
      exact ⟨⟨s, hs, ((hS s hs).1 k hk).1⟩, ⟨s, hs, ((hS s hs).1 k hk).2⟩⟩
    · intro k ⟨s, hs, hk⟩
      exact ⟨⟨s, hs, ((hS s hs).2.1 k hk).1⟩, ⟨s, hs, ((hS s hs).2.1 k hk).2⟩⟩
    · rintro ⟨s, hs, hn⟩
      obtain ⟨N, hN⟩ := (hS s hs).2.2 hn
      exact ⟨N, fun k hk i => ⟨s, hs, hN k hk i⟩⟩

def XTop : TopCat.{u} := TopCat.of XType.{u}

def RSubring (U : Opens XTop.{u}) : Subring (U → Val) where
  carrier := {g |
    (∀ k (h2 : pt k 2 ∈ U),
      g ⟨pt k 0, (U.2.1 k h2).1⟩ = g ⟨pt k 2, h2⟩ ∧
      g ⟨pt k 1, (U.2.1 k h2).2⟩ = g ⟨pt k 2, h2⟩) ∧
    (∀ k (h3 : pt k 3 ∈ U),
      g ⟨pt k 0, (U.2.2.1 k h3).1⟩ = g ⟨pt k 3, h3⟩ ∧
      g ⟨pt k 1, (U.2.2.1 k h3).2⟩ = shift (g ⟨pt k 3, h3⟩)) ∧
    (∀ (hn : ptNone ∈ U), ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin 4, ∀ (hi : pt k i ∈ U),
      g ⟨pt k i, hi⟩ = g ⟨ptNone, hn⟩)}
  zero_mem' := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, (map_zero shift).symm⟩,
    fun _ => ⟨0, fun _ _ _ _ => rfl⟩⟩
  one_mem' := ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, (map_one shift).symm⟩,
    fun _ => ⟨0, fun _ _ _ _ => rfl⟩⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun k h2 => ?_, fun k h3 => ?_, fun hn => ?_⟩
    · constructor
      · simp [(ha.1 k h2).1, (hb.1 k h2).1]
      · simp [(ha.1 k h2).2, (hb.1 k h2).2]
    · constructor
      · simp [(ha.2.1 k h3).1, (hb.2.1 k h3).1]
      · simp [(ha.2.1 k h3).2, (hb.2.1 k h3).2, map_add]
    · obtain ⟨Na, hNa⟩ := ha.2.2 hn
      obtain ⟨Nb, hNb⟩ := hb.2.2 hn
      exact ⟨max Na Nb, fun k hk i hi => by
        simp [hNa k (le_trans (le_max_left _ _) hk) i hi,
          hNb k (le_trans (le_max_right _ _) hk) i hi]⟩
  mul_mem' {a b} ha hb := by
    refine ⟨fun k h2 => ?_, fun k h3 => ?_, fun hn => ?_⟩
    · constructor
      · simp [(ha.1 k h2).1, (hb.1 k h2).1]
      · simp [(ha.1 k h2).2, (hb.1 k h2).2]
    · constructor
      · simp [(ha.2.1 k h3).1, (hb.2.1 k h3).1]
      · simp [(ha.2.1 k h3).2, (hb.2.1 k h3).2, map_mul]
    · obtain ⟨Na, hNa⟩ := ha.2.2 hn
      obtain ⟨Nb, hNb⟩ := hb.2.2 hn
      exact ⟨max Na Nb, fun k hk i hi => by
        simp [hNa k (le_trans (le_max_left _ _) hk) i hi,
          hNb k (le_trans (le_max_right _ _) hk) i hi]⟩
  neg_mem' {a} ha := by
    refine ⟨fun k h2 => ?_, fun k h3 => ?_, fun hn => ?_⟩
    · constructor
      · simp [(ha.1 k h2).1]
      · simp [(ha.1 k h2).2]
    · constructor
      · simp [(ha.2.1 k h3).1]
      · simp [(ha.2.1 k h3).2, map_neg]
    · obtain ⟨Na, hNa⟩ := ha.2.2 hn
      exact ⟨Na, fun k hk i hi => by simp [hNa k hk i hi]⟩

lemma r_none_shift {U : Opens XTop.{u}} (r : RSubring U) (hn : ptNone ∈ U) :
    shift (r.1 ⟨ptNone, hn⟩) = r.1 ⟨ptNone, hn⟩ := by
  obtain ⟨N1, hN1⟩ := U.2.2.2 hn
  obtain ⟨N2, hN2⟩ := r.2.2.2 hn
  let k := max N1 N2
  have hk1 : k ≥ N1 := le_max_left _ _
  have hk2 : k ≥ N2 := le_max_right _ _
  have h1 : pt k 1 ∈ U := hN1 k hk1 1
  have h3 : pt k 3 ∈ U := hN1 k hk1 3
  have e1 : r.1 ⟨pt k 1, h1⟩ = r.1 ⟨ptNone, hn⟩ := hN2 k hk2 1 h1
  have e3 : r.1 ⟨pt k 3, h3⟩ = r.1 ⟨ptNone, hn⟩ := hN2 k hk2 3 h3
  have hsh := (r.2.2.1 k h3).2
  rw [e1, e3] at hsh
  exact hsh.symm

def FSubgroup (U : Opens XTop.{u}) : AddSubgroup (U → Val) where
  carrier := {f |
    (∀ k (h1 : pt k 1 ∈ U), f ⟨pt k 1, h1⟩ = 0) ∧
    (∀ k (h2 : pt k 2 ∈ U), f ⟨pt k 0, (U.2.1 k h2).1⟩ = f ⟨pt k 2, h2⟩) ∧
    (∀ k (h3 : pt k 3 ∈ U), f ⟨pt k 0, (U.2.2.1 k h3).1⟩ = f ⟨pt k 3, h3⟩) ∧
    (∀ (hn : ptNone ∈ U), shift (f ⟨ptNone, hn⟩) = f ⟨ptNone, hn⟩ ∧
      ∃ N : ℕ, ∀ k ≥ N, ∀ i : Fin 4, ∀ (hi : pt k i ∈ U),
        f ⟨pt k i, hi⟩ = if i = 1 then 0 else f ⟨ptNone, hn⟩)}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ => ⟨map_zero shift, 0, fun _ _ i _ => by split_ifs <;> rfl⟩⟩
  add_mem' {a b} ha hb := by
    refine ⟨fun k h1 => by simp [ha.1 k h1, hb.1 k h1],
      fun k h2 => by simp [ha.2.1 k h2, hb.2.1 k h2],
      fun k h3 => by simp [ha.2.2.1 k h3, hb.2.2.1 k h3], fun hn => ?_⟩
    obtain ⟨hsa, Na, hNa⟩ := ha.2.2.2 hn
    obtain ⟨hsb, Nb, hNb⟩ := hb.2.2.2 hn
    refine ⟨by simp [map_add, hsa, hsb], max Na Nb, fun k hk i hi => ?_⟩
    have ea := hNa k (le_trans (le_max_left _ _) hk) i hi
    have eb := hNb k (le_trans (le_max_right _ _) hk) i hi
    change a ⟨pt k i, hi⟩ + b ⟨pt k i, hi⟩ = _
    rw [ea, eb]
    split_ifs <;> simp
  neg_mem' {a} ha := by
    refine ⟨fun k h1 => by simp [ha.1 k h1],
      fun k h2 => by simp [ha.2.1 k h2],
      fun k h3 => by simp [ha.2.2.1 k h3], fun hn => ?_⟩
    obtain ⟨hsa, Na, hNa⟩ := ha.2.2.2 hn
    refine ⟨by simp [map_neg, hsa], Na, fun k hk i hi => ?_⟩
    have ea := hNa k hk i hi
    change -(a ⟨pt k i, hi⟩) = _
    rw [ea]
    split_ifs <;> simp

def RRes {U V : Opens XTop.{u}} (h : V ≤ U) : RSubring U →+* RSubring V where
  toFun g := ⟨fun x => g.1 ⟨x.1, h x.2⟩,
    ⟨fun k h2 => g.2.1 k (h h2),
     fun k h3 => g.2.2.1 k (h h3),
     fun hn => by
       obtain ⟨N, hN⟩ := g.2.2.2 (h hn)
       exact ⟨N, fun k hk i hi => hN k hk i (h hi)⟩⟩⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def FRes {U V : Opens XTop.{u}} (h : V ≤ U) : FSubgroup U →+ FSubgroup V where
  toFun f := ⟨fun x => f.1 ⟨x.1, h x.2⟩,
    ⟨fun k h1 => f.2.1 k (h h1),
     fun k h2 => f.2.2.1 k (h h2),
     fun k h3 => f.2.2.2.1 k (h h3),
     fun hn => by
       obtain ⟨hs, N, hN⟩ := f.2.2.2.2 (h hn)
       exact ⟨hs, N, fun k hk i hi => hN k hk i (h hi)⟩⟩⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def RPresheaf : XTop.{u}.Presheaf CommRingCat.{u} where
  obj U := CommRingCat.of (RSubring U.unop)
  map {U V} f := CommRingCat.ofHom (RRes (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

def FPresheaf : XTop.{u}.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (FSubgroup U.unop)
  map {U V} f := AddCommGrpCat.ofHom (FRes (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

instance instModRF (U : Opens XTop.{u}) :
    Module (RPresheaf.{u}.obj (op U)) (FPresheaf.{u}.obj (op U)) where
  smul r f :=
    let r' : RSubring U := r
    let f' : FSubgroup U := f
    ⟨fun x => r'.1 x * f'.1 x, by
      refine ⟨fun k h1 => by simp [f'.2.1 k h1],
        fun k h2 => by simp [(r'.2.1 k h2).1, f'.2.2.1 k h2],
        fun k h3 => by simp [(r'.2.2.1 k h3).1, f'.2.2.2.1 k h3], fun hn => ?_⟩
      have hrs := r_none_shift r' hn
      obtain ⟨Nr, hNr⟩ := r'.2.2.2 hn
      obtain ⟨hfs, Nf, hNf⟩ := f'.2.2.2.2 hn
      refine ⟨by simp [map_mul, hrs, hfs], max Nr Nf, fun k hk i hi => ?_⟩
      have er := hNr k (le_trans (le_max_left _ _) hk) i hi
      have ef := hNf k (le_trans (le_max_right _ _) hk) i hi
      dsimp only
      rw [er, ef]
      split_ifs <;> simp⟩
  one_smul f := by apply Subtype.ext; funext x; exact one_mul (f.1 x)
  mul_smul r s f := by apply Subtype.ext; funext x; exact mul_assoc (r.1 x) (s.1 x) (f.1 x)
  smul_zero r := by apply Subtype.ext; funext x; exact mul_zero (r.1 x)
  smul_add r f g := by apply Subtype.ext; funext x; exact mul_add (r.1 x) (f.1 x) (g.1 x)
  add_smul r s f := by apply Subtype.ext; funext x; exact add_mul (r.1 x) (s.1 x) (f.1 x)
  zero_smul f := by apply Subtype.ext; funext x; exact zero_mul (f.1 x)

lemma R_isSheaf : RPresheaf.{u}.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat.{u}) RPresheaf.{u}]
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  have hmem : ∀ x : ↑(iSup U), ∃ i : ι, x.1 ∈ U i := by
    intro x
    have hx := x.2
    rw [Opens.mem_iSup] at hx
    exact hx
  let gfun : ↑(iSup U) → Val := fun x =>
    let i := (hmem x).choose
    (sf i).1 ⟨x.1, (hmem x).choose_spec⟩
  have hg_eq : ∀ (i : ι) (x : ↑(U i)),
      gfun ⟨x.1, le_iSup U i x.2⟩ = (sf i).1 x := by
    intro i x
    dsimp only [gfun]
    set j := (hmem ⟨x.1, le_iSup U i x.2⟩).choose
    have hj : x.1 ∈ U j := (hmem ⟨x.1, le_iSup U i x.2⟩).choose_spec
    have hcomp := hcompat j i
    have hval := congrArg (fun (s : RSubring (U j ⊓ U i)) => s.1 ⟨x.1, ⟨hj, x.2⟩⟩) hcomp
    exact hval
  have hg_mem : gfun ∈ (RSubring (iSup U)).carrier := by
    refine ⟨?_, ?_, ?_⟩
    · intro k h2
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h2
      have h0 : pt k 0 ∈ U i := ((U i).2.1 k hi).1
      have h1 : pt k 1 ∈ U i := ((U i).2.1 k hi).2
      rw [hg_eq i ⟨pt k 0, h0⟩, hg_eq i ⟨pt k 1, h1⟩, hg_eq i ⟨pt k 2, hi⟩]
      exact (sf i).2.1 k hi
    · intro k h3
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h3
      have h0 : pt k 0 ∈ U i := ((U i).2.2.1 k hi).1
      have h1 : pt k 1 ∈ U i := ((U i).2.2.1 k hi).2
      rw [hg_eq i ⟨pt k 0, h0⟩, hg_eq i ⟨pt k 1, h1⟩, hg_eq i ⟨pt k 3, hi⟩]
      exact (sf i).2.2.1 k hi
    · intro hn
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hn
      obtain ⟨N1, hN1⟩ := (U i).2.2.2 hi
      obtain ⟨N2, hN2⟩ := (sf i).2.2.2 hi
      refine ⟨max N1 N2, fun k hk j hj => ?_⟩
      have hjUi : pt k j ∈ U i := hN1 k (le_trans (le_max_left _ _) hk) j
      rw [hg_eq i ⟨pt k j, hjUi⟩, hg_eq i ⟨ptNone, hi⟩]
      exact hN2 k (le_trans (le_max_right _ _) hk) j hjUi
  let gl : RSubring (iSup U) := ⟨gfun, hg_mem⟩
  refine ⟨gl, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hg_eq i x
  · intro gl' hgl'
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := hmem x
    have h1 := congrArg (fun (s : RSubring (U i)) => s.1 ⟨x.1, hi⟩) (hgl' i)
    have h2 := hg_eq i ⟨x.1, hi⟩
    exact h1.trans h2.symm

lemma F_isSheaf : FPresheaf.{u}.IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget AddCommGrpCat.{u}) FPresheaf.{u}]
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  have hmem : ∀ x : ↑(iSup U), ∃ i : ι, x.1 ∈ U i := by
    intro x
    have hx := x.2
    rw [Opens.mem_iSup] at hx
    exact hx
  let ffun : ↑(iSup U) → Val := fun x =>
    let i := (hmem x).choose
    (sf i).1 ⟨x.1, (hmem x).choose_spec⟩
  have hf_eq : ∀ (i : ι) (x : ↑(U i)),
      ffun ⟨x.1, le_iSup U i x.2⟩ = (sf i).1 x := by
    intro i x
    dsimp only [ffun]
    set j := (hmem ⟨x.1, le_iSup U i x.2⟩).choose
    have hj : x.1 ∈ U j := (hmem ⟨x.1, le_iSup U i x.2⟩).choose_spec
    have hcomp := hcompat j i
    have hval := congrArg (fun (s : FSubgroup (U j ⊓ U i)) => s.1 ⟨x.1, ⟨hj, x.2⟩⟩) hcomp
    exact hval
  have hf_mem : ffun ∈ (FSubgroup (iSup U)).carrier := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k h1
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h1
      rw [hf_eq i ⟨pt k 1, hi⟩]
      exact (sf i).2.1 k hi
    · intro k h2
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h2
      have h0 : pt k 0 ∈ U i := ((U i).2.1 k hi).1
      rw [hf_eq i ⟨pt k 0, h0⟩, hf_eq i ⟨pt k 2, hi⟩]
      exact (sf i).2.2.1 k hi
    · intro k h3
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h3
      have h0 : pt k 0 ∈ U i := ((U i).2.2.1 k hi).1
      rw [hf_eq i ⟨pt k 0, h0⟩, hf_eq i ⟨pt k 3, hi⟩]
      exact (sf i).2.2.2.1 k hi
    · intro hn
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hn
      obtain ⟨N1, hN1⟩ := (U i).2.2.2 hi
      obtain ⟨hsh, N2, hN2⟩ := (sf i).2.2.2.2 hi
      refine ⟨by rw [hf_eq i ⟨ptNone, hi⟩]; exact hsh, max N1 N2, fun k hk j hj => ?_⟩
      have hjUi : pt k j ∈ U i := hN1 k (le_trans (le_max_left _ _) hk) j
      rw [hf_eq i ⟨pt k j, hjUi⟩, hf_eq i ⟨ptNone, hi⟩]
      exact hN2 k (le_trans (le_max_right _ _) hk) j hjUi
  let gl : FSubgroup (iSup U) := ⟨ffun, hf_mem⟩
  refine ⟨gl, ?_, ?_⟩
  · intro i
    apply Subtype.ext
    funext x
    exact hf_eq i x
  · intro gl' hgl'
    apply Subtype.ext
    funext x
    obtain ⟨i, hi⟩ := hmem x
    have h1 := congrArg (fun (s : FSubgroup (U i)) => s.1 ⟨x.1, hi⟩) (hgl' i)
    have h2 := hf_eq i ⟨x.1, hi⟩
    exact h1.trans h2.symm

def globalGen : FSubgroup (⊤ : Opens XTop.{u}) :=
  ⟨fun x =>
    match x.1.down with
    | none => 1
    | some (_, i) => if i = 1 then 0 else 1,
   ⟨fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ _ => rfl,
    fun _ => ⟨map_one shift, 0, fun _ _ i _ => by
      change (if i = 1 then (0 : Val) else 1) = if i = 1 then 0 else 1
      rfl⟩⟩⟩

def openSing0 (k : ℕ) : Opens XTop.{u} :=
  ⟨{pt k 0},
   ⟨fun m hm => by exfalso; have := (pt_inj hm).2; exact absurd this (by decide),
    fun m hm => by exfalso; have := (pt_inj hm).2; exact absurd this (by decide),
    fun hn => by exfalso; exact pt_ne_ptNone k 0 hn.symm⟩⟩

def openSing1 (k : ℕ) : Opens XTop.{u} :=
  ⟨{pt k 1},
   ⟨fun m hm => by exfalso; have := (pt_inj hm).2; exact absurd this (by decide),
    fun m hm => by exfalso; have := (pt_inj hm).2; exact absurd this (by decide),
    fun hn => by exfalso; exact pt_ne_ptNone k 1 hn.symm⟩⟩

def openLeg2 (k : ℕ) : Opens XTop.{u} :=
  ⟨{pt k 0, pt k 1, pt k 2},
   ⟨fun m hm => by
      rcases hm with h | h | h
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · obtain ⟨rfl, _⟩ := pt_inj h
        exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
    fun m hm => by
      rcases hm with h | h | h
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide),
    fun hn => by
      exfalso
      rcases hn with h | h | h
      · exact pt_ne_ptNone k 0 h.symm
      · exact pt_ne_ptNone k 1 h.symm
      · exact pt_ne_ptNone k 2 h.symm⟩⟩

def openLeg3 (k : ℕ) : Opens XTop.{u} :=
  ⟨{pt k 0, pt k 1, pt k 3},
   ⟨fun m hm => by
      rcases hm with h | h | h
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide),
    fun m hm => by
      rcases hm with h | h | h
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · exfalso; exact absurd (pt_inj h).2 (by decide)
      · obtain ⟨rfl, _⟩ := pt_inj h
        exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩,
    fun hn => by
      exfalso
      rcases hn with h | h | h
      · exact pt_ne_ptNone k 0 h.symm
      · exact pt_ne_ptNone k 1 h.symm
      · exact pt_ne_ptNone k 3 h.symm⟩⟩

def openTail (N : ℕ) : Opens XTop.{u} :=
  ⟨{x | x = ptNone ∨ ∃ k ≥ N, ∃ i : Fin 4, x = pt k i},
   ⟨fun m hm => by
      rcases hm with h | ⟨k, hk, i, h⟩
      · exfalso; exact pt_ne_ptNone m 2 h
      · obtain ⟨rfl, _⟩ := pt_inj h
        exact ⟨Or.inr ⟨m, hk, 0, rfl⟩, Or.inr ⟨m, hk, 1, rfl⟩⟩,
    fun m hm => by
      rcases hm with h | ⟨k, hk, i, h⟩
      · exfalso; exact pt_ne_ptNone m 3 h
      · obtain ⟨rfl, _⟩ := pt_inj h
        exact ⟨Or.inr ⟨m, hk, 0, rfl⟩, Or.inr ⟨m, hk, 1, rfl⟩⟩,
    fun _ => ⟨N, fun k hk i => Or.inr ⟨k, hk, i, rfl⟩⟩⟩⟩

def openCircle (k : ℕ) : Opens XTop.{u} :=
  ⟨{x | ∃ i : Fin 4, x = pt k i},
   ⟨fun m ⟨i, hi⟩ => by
      obtain ⟨rfl, _⟩ := pt_inj hi
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
    fun m ⟨i, hi⟩ => by
      obtain ⟨rfl, _⟩ := pt_inj hi
      exact ⟨⟨0, rfl⟩, ⟨1, rfl⟩⟩,
    fun ⟨i, hi⟩ => by exfalso; exact pt_ne_ptNone k i hi.symm⟩⟩

lemma locally_fg :
    ∀ x : XTop.{u}, ∃ U : Opens XTop.{u}, x ∈ U ∧
      ∃ (n : ℕ) (s : Fin n → FPresheaf.{u}.obj (op U)),
        ∀ (V : Opens XTop.{u}) (h : V ≤ U) (t : FPresheaf.{u}.obj (op V)) (y : XTop.{u}), y ∈ V →
          ∃ (W : Opens XTop.{u}) (k : W ≤ V), y ∈ W ∧
            generatedOn RPresheaf.{u} FPresheaf.{u} (k.trans h) s
              (FPresheaf.{u}.map (homOfLE k).op t) := by
  intro x
  refine ⟨⊤, trivial, 1, fun _ => globalGen.{u}, ?_⟩
  intro V _ t y hyV
  rcases y with ⟨y0⟩
  cases y0 with
  | none =>
    have hnV : ptNone ∈ V := hyV
    obtain ⟨N1, hN1⟩ := V.2.2.2 hnV
    obtain ⟨hsh, N2, hN2⟩ := t.2.2.2.2 hnV
    let N := max N1 N2
    have hWV : openTail.{u} N ≤ V := by
      intro z hz
      rcases hz with rfl | ⟨k, hk, i, rfl⟩
      · exact hnV
      · exact hN1 k (le_trans (le_max_left _ _) hk) i
    refine ⟨openTail.{u} N, hWV, Or.inl rfl, ?_⟩
    let c : Val := t.1 ⟨ptNone, hnV⟩
    let r0 : RSubring (openTail.{u} N) :=
      ⟨fun _ => c,
       ⟨fun _ _ => ⟨rfl, rfl⟩,
        fun _ _ => ⟨rfl, hsh.symm⟩,
        fun _ => ⟨0, fun _ _ _ _ => rfl⟩⟩⟩
    refine ⟨fun _ => r0, ?_⟩
    rw [Fin.sum_univ_one]
    apply Subtype.ext
    funext ⟨z, hz⟩
    change t.1 ⟨z, hWV hz⟩ = c * (globalGen.{u}.1 ⟨z, trivial⟩)
    rcases hz with rfl | ⟨k, hk, i, rfl⟩
    · simp [c, globalGen, ptNone]
    · have ht := hN2 k (le_trans (le_max_right _ _) hk) i (hWV (Or.inr ⟨k, hk, i, rfl⟩))
      rw [ht]
      change (if i = 1 then (0 : Val) else c) = c * (if i = 1 then (0 : Val) else 1)
      split_ifs <;> simp
  | some ki =>
    rcases ki with ⟨k, i⟩
    fin_cases i
    · have h0V : pt k 0 ∈ V := hyV
      have hWV : openSing0.{u} k ≤ V := fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; exact h0V
      refine ⟨openSing0.{u} k, hWV, rfl, ?_⟩
      let r0 : RSubring (openSing0.{u} k) :=
        ⟨fun _ => t.1 ⟨pt k 0, h0V⟩,
         ⟨fun m hm => by exfalso; exact absurd (pt_inj hm).2 (by decide),
          fun m hm => by exfalso; exact absurd (pt_inj hm).2 (by decide),
          fun hn => by exfalso; exact pt_ne_ptNone k 0 hn.symm⟩⟩
      refine ⟨fun _ => r0, ?_⟩
      rw [Fin.sum_univ_one]
      apply Subtype.ext
      funext ⟨z, hz⟩
      have hz0 : z = pt k 0 := hz
      subst hz0
      change t.1 ⟨pt k 0, h0V⟩ = t.1 ⟨pt k 0, h0V⟩ * globalGen.{u}.1 ⟨pt k 0, trivial⟩
      simp [globalGen, pt]
    · have h1V : pt k 1 ∈ V := hyV
      have hWV : openSing1.{u} k ≤ V := fun z hz => by
        rw [Set.mem_singleton_iff.mp hz]; exact h1V
      refine ⟨openSing1.{u} k, hWV, rfl, ?_⟩
      refine ⟨fun _ => 0, ?_⟩
      rw [Fin.sum_univ_one]
      apply Subtype.ext
      funext ⟨z, hz⟩
      have hz1 : z = pt k 1 := hz
      subst hz1
      change t.1 ⟨pt k 1, h1V⟩ = 0 * _
      rw [t.2.1 k h1V, zero_mul]
    · have h2V : pt k 2 ∈ V := hyV
      have hWV : openLeg2.{u} k ≤ V := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact (V.2.1 k h2V).1
        · exact (V.2.1 k h2V).2
        · exact h2V
      refine ⟨openLeg2.{u} k, hWV, Or.inr (Or.inr rfl), ?_⟩
      let c : Val := t.1 ⟨pt k 2, h2V⟩
      let r0 : RSubring (openLeg2.{u} k) :=
        ⟨fun _ => c,
         ⟨fun _ _ => ⟨rfl, rfl⟩,
          fun m hm => by
            exfalso
            rcases hm with h | h | h
            · exact absurd (pt_inj h).2 (by decide)
            · exact absurd (pt_inj h).2 (by decide)
            · exact absurd (pt_inj h).2 (by decide),
          fun hn => by
            exfalso
            rcases hn with h | h | h
            · exact pt_ne_ptNone k 0 h.symm
            · exact pt_ne_ptNone k 1 h.symm
            · exact pt_ne_ptNone k 2 h.symm⟩⟩
      refine ⟨fun _ => r0, ?_⟩
      rw [Fin.sum_univ_one]
      apply Subtype.ext
      funext ⟨z, hz⟩
      change t.1 ⟨z, hWV hz⟩ = c * globalGen.{u}.1 ⟨z, trivial⟩
      rcases hz with rfl | rfl | rfl
      · rw [t.2.2.1 k h2V]; simp [c, globalGen, pt]
      · rw [t.2.1 k (V.2.1 k h2V).2]; simp [globalGen, pt]
      · simp [c, globalGen, pt]
    · have h3V : pt k 3 ∈ V := hyV
      have hWV : openLeg3.{u} k ≤ V := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        · exact (V.2.2.1 k h3V).1
        · exact (V.2.2.1 k h3V).2
        · exact h3V
      refine ⟨openLeg3.{u} k, hWV, Or.inr (Or.inr rfl), ?_⟩
      let c : Val := t.1 ⟨pt k 3, h3V⟩
      let r0 : RSubring (openLeg3.{u} k) :=
        ⟨fun x =>
          match x.1.down with
          | some (_, i) => if i = 1 then shift c else c
          | none => c,
         ⟨fun m hm => by
            exfalso
            rcases hm with h | h | h
            · exact absurd (pt_inj h).2 (by decide)
            · exact absurd (pt_inj h).2 (by decide)
            · exact absurd (pt_inj h).2 (by decide),
          fun m hm => by
            have hmk : m = k := by
              rcases hm with h | h | h
              · exfalso; exact absurd (pt_inj h).2 (by decide)
              · exfalso; exact absurd (pt_inj h).2 (by decide)
              · exact (pt_inj h).1
            subst hmk
            simp [pt],
          fun hn => by
            exfalso
            rcases hn with h | h | h
            · exact pt_ne_ptNone k 0 h.symm
            · exact pt_ne_ptNone k 1 h.symm
            · exact pt_ne_ptNone k 3 h.symm⟩⟩
      refine ⟨fun _ => r0, ?_⟩
      rw [Fin.sum_univ_one]
      apply Subtype.ext
      funext ⟨z, hz⟩
      change t.1 ⟨z, hWV hz⟩ = r0.1 ⟨z, hz⟩ * globalGen.{u}.1 ⟨z, trivial⟩
      rcases hz with rfl | rfl | rfl
      · rw [t.2.2.2.1 k h3V]; simp [r0, c, globalGen, pt]
      · rw [t.2.1 k (V.2.2.1 k h3V).2]; simp [globalGen, pt]
      · simp [r0, c, globalGen, pt]

lemma r_circle_const (k : ℕ) (r : RSubring (openCircle.{u} k)) :
    ∀ m : ℤ, r.1 ⟨pt k 0, ⟨0, rfl⟩⟩ m = r.1 ⟨pt k 0, ⟨0, rfl⟩⟩ 0 := by
  have h02 := (r.2.1 k ⟨2, rfl⟩).1
  have h12 := (r.2.1 k ⟨2, rfl⟩).2
  have h03 := (r.2.2.1 k ⟨3, rfl⟩).1
  have h13 := (r.2.2.1 k ⟨3, rfl⟩).2
  have hsh : shift (r.1 ⟨pt k 0, ⟨0, rfl⟩⟩) = r.1 ⟨pt k 0, ⟨0, rfl⟩⟩ := by
    calc shift (r.1 ⟨pt k 0, ⟨0, rfl⟩⟩)
        = shift (r.1 ⟨pt k 3, ⟨3, rfl⟩⟩) := by rw [h03]
      _ = r.1 ⟨pt k 1, ⟨1, rfl⟩⟩ := h13.symm
      _ = r.1 ⟨pt k 2, ⟨2, rfl⟩⟩ := h12
      _ = r.1 ⟨pt k 0, ⟨0, rfl⟩⟩ := h02.symm
  exact eq_const_of_shift_eq hsh

def circleSection (k : ℕ) (v : Val) : FSubgroup (openCircle.{u} k) :=
  ⟨fun x =>
    match x.1.down with
    | some (_, i) => if i = 1 then 0 else v
    | none => 0,
   ⟨fun m hm => by simp [pt],
    fun m hm => by simp [pt],
    fun m hm => by simp [pt],
    fun hn => by exfalso; rcases hn with ⟨i, hi⟩; exact pt_ne_ptNone k i hi.symm⟩⟩

lemma not_sectionwise_fg :
    ¬ (∃ U : Opens XTop.{u}, ptNone.{u} ∈ U ∧
        ∃ (n : ℕ) (s : Fin n → FPresheaf.{u}.obj (op U)),
          ∀ (V : Opens XTop.{u}) (h : V ≤ U) (t : FPresheaf.{u}.obj (op V)),
            generatedOn RPresheaf.{u} FPresheaf.{u} h s t) := by
  classical
  rintro ⟨U, hnU, n, s, hgen⟩
  obtain ⟨N, hN⟩ := U.2.2.2 hnU
  have hVU : openCircle.{u} N ≤ U := by
    rintro z ⟨i, rfl⟩
    exact hN N le_rfl i
  let evalSpan : (Fin n → ZMod 2) → Val := fun c m =>
    ∑ i : Fin n, c i * (s i).1 ⟨pt N 0, hVU ⟨0, rfl⟩⟩ m
  let img : Finset Val := Finset.univ.image evalSpan
  have hcard_img : img.card ≤ 2 ^ n := by
    calc img.card ≤ (Finset.univ : Finset (Fin n → ZMod 2)).card := Finset.card_image_le
      _ = Fintype.card (Fin n → ZMod 2) := Finset.card_univ
      _ = 2 ^ n := by simp [ZMod.card]
  let delta : Fin (2 ^ n + 1) → Val := fun j m => if m = (j.val : ℤ) then 1 else 0
  have hdelta_inj : Function.Injective delta := by
    intro a b hab
    have h1 : delta a (a.val : ℤ) = delta b (a.val : ℤ) := congrFun hab (a.val : ℤ)
    simp only [delta, ↓reduceIte] at h1
    by_contra hne
    have hne' : (a.val : ℤ) ≠ (b.val : ℤ) := by
      intro heq
      exact hne (Fin.ext (Int.ofNat.inj heq))
    rw [if_neg hne'] at h1
    exact one_ne_zero h1
  let deltas : Finset Val := Finset.univ.image delta
  have hcard_deltas : deltas.card = 2 ^ n + 1 := by
    rw [Finset.card_image_of_injective _ hdelta_inj, Finset.card_fin]
  have hnot_sub : ¬ deltas ⊆ img := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  obtain ⟨v, hv_del, hv_not⟩ := Finset.not_subset.mp hnot_sub
  obtain ⟨r, hr⟩ := hgen (openCircle.{u} N) hVU (circleSection.{u} N v)
  have hv_mem : v ∈ img := by
    refine Finset.mem_image.mpr ⟨fun i => (r i).1 ⟨pt N 0, ⟨0, rfl⟩⟩ 0, Finset.mem_univ _, ?_⟩
    funext m
    have hpt := congrArg (fun (f : FSubgroup (openCircle.{u} N)) => f.1 ⟨pt N 0, ⟨0, rfl⟩⟩ m) hr
    have hsum : (∑ i : Fin n, r i • FPresheaf.{u}.map (homOfLE hVU).op (s i)).1
        ⟨pt N 0, ⟨0, rfl⟩⟩ m =
        ∑ i : Fin n, (r i).1 ⟨pt N 0, ⟨0, rfl⟩⟩ m * (s i).1 ⟨pt N 0, hVU ⟨0, rfl⟩⟩ m := by
      induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; rfl
      | @cons a t ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        change (r a • FPresheaf.{u}.map (homOfLE hVU).op (s a)).1 ⟨pt N 0, ⟨0, rfl⟩⟩ m +
            (∑ i ∈ t, r i • FPresheaf.{u}.map (homOfLE hVU).op (s i)).1 ⟨pt N 0, ⟨0, rfl⟩⟩ m = _
        rw [ih]
        rfl
    rw [hsum] at hpt
    have hlhs : (circleSection.{u} N v).1 ⟨pt N 0, ⟨0, rfl⟩⟩ m = v m := by simp [circleSection, pt]
    rw [hlhs] at hpt
    rw [hpt]
    dsimp [evalSpan]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [r_circle_const N (r i) m]
  exact hv_not hv_mem

theorem main_proof :
    ¬ (∀ (X : TopCat.{u}) (R : X.Presheaf CommRingCat.{u})
        (F : X.Presheaf AddCommGrpCat.{u})
        [∀ U : Opens X, Module (R.obj (op U)) (F.obj (op U))],
        R.IsSheaf → F.IsSheaf →
        (∀ (U V : Opens X) (h : V ≤ U) (r : R.obj (op U)) (t : F.obj (op U)),
          F.map (homOfLE h).op (r • t) =
            R.map (homOfLE h).op r • F.map (homOfLE h).op t) →
        (∀ x : X, ∃ U : Opens X, x ∈ U ∧
          ∃ (n : ℕ) (s : Fin n → F.obj (op U)),
            ∀ (V : Opens X) (h : V ≤ U) (t : F.obj (op V)) (y : X), y ∈ V →
              ∃ (W : Opens X) (k : W ≤ V), y ∈ W ∧
                generatedOn R F (k.trans h) s (F.map (homOfLE k).op t)) →
        ∀ x : X, ∃ U : Opens X, x ∈ U ∧
          ∃ (n : ℕ) (s : Fin n → F.obj (op U)),
            ∀ (V : Opens X) (h : V ≤ U) (t : F.obj (op V)),
              generatedOn R F h s t) := by
  intro hall
  have hres := hall XTop.{u} RPresheaf.{u} FPresheaf.{u}
    R_isSheaf.{u} F_isSheaf.{u}
    (fun _ _ _ _ _ => rfl)
    locally_fg.{u}
    ptNone.{u}
  exact not_sectionwise_fg.{u} hres

end Mo196244Proof

theorem OMA.solution : type_of% @OMA.S_mo_196244.main :=
  Mo196244Proof.main_proof
