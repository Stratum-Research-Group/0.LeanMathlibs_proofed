import Desingularization.SemistableReduction.SeriesFamilies.TorusCharacter

universe u u_1

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.isUnit_prodOneAddXPow (R : Type u_1) [CommRing R] {n : ℕ} (a : Fin n → ℕ) :
    IsUnit (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.prodOneAddXPow R a) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.constantCoeff_prodOneAddXPow]
  exact isUnit_one

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.exists_expand_eq_of_isTorusPresentation {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    {G : Desingularization.LogRegularModels.TorusGrading k K j} {p : Desingularization.SemistableReduction.BallPresentations.LocalPresentation k K} (hp : Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation G p) :
    ∃ h : p.N = j, ∀ (l : Fin j → ℤ) (f : K), f ∈ G.pc l →
      p.τ f = MvPowerSeries.C f * Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.character K (fun i : Fin p.N => l (Fin.cast h i)) := by
  obtain ⟨_, _, h, H⟩ := hp
  refine ⟨h, fun l f hf => ?_⟩
  have e1 := H l f hf
  have e2 := Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.character_mul_prodOneAddXPow K (fun i : Fin p.N => l (Fin.cast h i))
  simp only [Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.prodOneAddXPow] at e2
  have hu : IsUnit (∏ i : Fin p.N, (1 + MvPowerSeries.X i : MvPowerSeries (Fin p.N) K) ^ (-l (Fin.cast h i)).toNat) := by
    have := Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.isUnit_prodOneAddXPow K (fun i : Fin p.N => (-l (Fin.cast h i)).toNat)
    simpa only [Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.prodOneAddXPow] using this
  apply hu.mul_right_cancel
  rw [e1, mul_assoc, e2]

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.algHom_ext_of_homogeneous {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    {L : Type u_1} [CommRing L] [Algebra k L] (G : Desingularization.LogRegularModels.TorusGrading k K j) (φ ψ : K →ₐ[k] L)
    (h : ∀ (l : Fin j → ℤ) (f : K), f ∈ G.pc l → φ f = ψ f) : φ = ψ := by
  have hS : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := by
    intro x hx
    exact Submodule.iSup_induction G.pc (motive := fun y => φ y = ψ y) hx (fun l y hy => h l y hy)
      (by rw [map_zero, map_zero]) (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  ext x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hu : IsUnit (φ b) := (IsUnit.mk0 b hb0).map φ
  apply hu.mul_right_cancel
  calc φ (a / b) * φ b = φ a := by rw [← map_mul, div_mul_cancel₀ a hb0]
    _ = ψ a := hS a ha
    _ = ψ (a / b) * ψ b := by rw [← map_mul, div_mul_cancel₀ a hb0]
    _ = ψ (a / b) * φ b := by rw [hS b hb]

noncomputable def Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistComponent {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (l : Fin j → ℤ) : G.pc l →ₗ[k] MvPowerSeries (Fin j) K :=
  LinearMap.mulRight k (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.character K l) ∘ₗ
    ((Algebra.ofId K (MvPowerSeries (Fin j) K)).restrictScalars k).toLinearMap ∘ₗ (G.pc l).subtype

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistComponent_apply {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (l : Fin j → ℤ) (f : G.pc l) :
    Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistComponent G l f = MvPowerSeries.C (f : K) * Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.character K l := by
  rfl

noncomputable def Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) : (Π₀ l : Fin j → ℤ, G.pc l) →ₗ[k] K :=
  DFinsupp.lsum ℕ fun l => (G.pc l).subtype

noncomputable def Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumTwistedComponents {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) : (Π₀ l : Fin j → ℤ, G.pc l) →ₗ[k] MvPowerSeries (Fin j) K :=
  DFinsupp.lsum ℕ (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistComponent G)

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.ker_sumComponents_eq_bot {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) : LinearMap.ker (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents G) = ⊥ :=
  LinearMap.ker_eq_bot.mpr G.indep.dfinsupp_lsum_injective

noncomputable def Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistLinear {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) : K →ₗ[k] MvPowerSeries (Fin j) K :=
  Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumTwistedComponents G ∘ₗ (LinearMap.exists_leftInverse_of_injective (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents G) (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.ker_sumComponents_eq_bot G)).choose

theorem Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistLinear_of_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ}
    (G : Desingularization.LogRegularModels.TorusGrading k K j) (l : Fin j → ℤ) (f : K) (hf : f ∈ G.pc l) :
    Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistLinear G f = MvPowerSeries.C f * Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.character K l := by
  have hL : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents G (DFinsupp.single l ⟨f, hf⟩) = f := by
    simp [Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents]
  have hg := (LinearMap.exists_leftInverse_of_injective (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumComponents G) (Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.ker_sumComponents_eq_bot G)).choose_spec
  have hs := LinearMap.congr_fun hg (DFinsupp.single l ⟨f, hf⟩)
  rw [LinearMap.comp_apply, hL, LinearMap.id_apply] at hs
  rw [Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistLinear, LinearMap.comp_apply, hs, Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.sumTwistedComponents, DFinsupp.lsum_single, Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations.twistComponent_apply]
