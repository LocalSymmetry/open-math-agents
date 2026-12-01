import OMAStatements.S_mo_465882

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_465882.main := by
  intro k n a b A B L T kb
  have hLsymm : L.IsHermitian := by
    show (A * A.transpose + B.transpose * B).conjTranspose = _
    simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_add, Matrix.transpose_mul]
    rfl
  have hT : T.IsSymmetric := (Matrix.isHermitian_iff_isSymmetric).1 hLsymm
  set K := LinearMap.ker T with hK
  have hV : ∀ v ∈ Kᗮ, T v ∈ Kᗮ := by
    intro v hv
    rw [Submodule.mem_orthogonal] at hv ⊢
    intro u hu
    rw [← hT u v]
    have : T u = 0 := hu
    simp [this]
  have hW : ∀ v ∈ K, T v ∈ K := by
    intro v hv
    have : T v = 0 := hv
    rw [this]; exact K.zero_mem
  set T' := T.restrict hV with hT'
  have h0 : T.restrict hW = 0 := by
    ext v
    simp [LinearMap.restrict_apply]
  have hfin : Module.finrank ℝ K = n := by
    rw [Module.finrank_eq_card_basis kb]; simp
  have hfin' : Module.finrank ℝ Kᗮ = k - n := by
    have := K.finrank_add_finrank_orthogonal
    rw [hfin, finrank_euclideanSpace_fin] at this
    omega
  -- characteristic polynomial splits
  have hcompl : IsCompl K Kᗮ := Submodule.isCompl_orthogonal K
  set e := Submodule.prodEquivOfIsCompl K Kᗮ hcompl with he
  have hconj : e.conj ((T.restrict hW).prodMap T') = T := by
    apply LinearMap.ext
    intro x
    rw [LinearEquiv.conj_apply]
    obtain ⟨y, rfl⟩ := e.surjective x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rcases y with ⟨y1, y2⟩
    simp [he, Submodule.coe_prodEquivOfIsCompl', LinearMap.restrict_apply, hT', map_add]
  have hcp : T.charpoly = Polynomial.X ^ n * T'.charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap, h0, LinearMap.charpoly_zero, hfin]
  have hLT : L.charpoly = T.charpoly := by
    show L.charpoly = (Matrix.toEuclideanLin L).charpoly
    rw [Matrix.toEuclideanLin_eq_toLin, Matrix.charpoly_toLin]
  let U : OrthonormalBasis (Fin (k - n)) ℝ Kᗮ := (stdOrthonormalBasis ℝ Kᗮ).reindex (finCongr hfin')
  refine ⟨U, ?_⟩
  have hC : (fun i j => ⟪(U i : EuclideanSpace ℝ (Fin k)), T (U j)⟫_ℝ : Matrix (Fin (k - n)) (Fin (k - n)) ℝ)
      = LinearMap.toMatrix U.toBasis U.toBasis T' := by
    ext i j
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      OrthonormalBasis.coe_toBasis]
    rfl
  intro C
  have hC' : C = LinearMap.toMatrix U.toBasis U.toBasis T' := hC
  refine ⟨?_, ?_⟩
  · rw [hC', LinearMap.det_toMatrix]
    intro hd
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot] at hd
    apply hd
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h1 : T v = 0 := by
      have : T' v = 0 := hv
      have := congrArg Subtype.val this
      simpa [hT', LinearMap.restrict_apply] using this
    have h2 : (v : EuclideanSpace ℝ (Fin k)) ∈ K := h1
    have h3 : (v : EuclideanSpace ℝ (Fin k)) = 0 := by
      have := Submodule.inf_orthogonal_eq_bot K
      have hm : (v : EuclideanSpace ℝ (Fin k)) ∈ K ⊓ Kᗮ := ⟨h2, v.2⟩
      rw [this] at hm
      exact hm
    exact Subtype.ext h3
  · rw [hLT, hcp, hC', LinearMap.charpoly_toMatrix]
