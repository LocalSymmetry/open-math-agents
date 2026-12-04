import OMAStatements.S_mo_280675

-- Problem: Injective sheaf of O_X modules (MathOverflow 280675)
-- Upstream: formal-conjectures statements/mo-280675.lean:0 (declaration OMA.S_mo_280675.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Disproof: over R = Z_2, K = Q_2, the sheaf F = (0, K) has injective parts but is not injective:
-- the identity of G = (0, K) does not extend along G -> H = (R, K, algebraMap).

open OMA.S_mo_280675

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280675.main) := by
  intro h
  let F : Sh ℤ_[2] ℚ_[2] :=
    { A := PUnit.{1}, B := ℚ_[2], res := 0, compat := by intro r a; simp }
  let H : Sh ℤ_[2] ℚ_[2] :=
    { A := ℤ_[2], B := ℚ_[2], res := (algebraMap ℤ_[2] ℚ_[2]).toAddMonoidHom,
      compat := by
        intro r a
        simp [Algebra.smul_def] }
  have hA : Module.Injective ℤ_[2] F.A :=
    Module.Baer.injective (fun _ _ => ⟨0, fun _ _ => Subsingleton.elim _ _⟩)
  have hB : Module.Injective ℚ_[2] F.B := Module.injective_of_isSemisimpleRing ℚ_[2] ℚ_[2]
  have hF : Inj F := (h ℤ_[2] ℚ_[2] F).2 ⟨hA, hB⟩
  let i : Hom F H :=
    { a := 0, b := LinearMap.id, comm := by intro x; simp [F, H] }
  let f : Hom F F :=
    { a := LinearMap.id, b := LinearMap.id, comm := by intro x; rfl }
  obtain ⟨g, _, hgb⟩ := hF F H i (fun x y _ => Subsingleton.elim x y)
    (fun x y hxy => hxy) f
  have h1 := g.comm 1
  have h2 : g.b (H.res 1) = 1 := by
    have := hgb 1
    simpa [i, f, H] using this
  rw [← h1] at h2
  simp [F] at h2
