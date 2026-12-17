import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.SupNormEvaluation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma subst_inl_left {σ τ : Type} [Finite σ] [Finite τ] (f : MvPowerSeries σ P) :
    subst (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0))
      (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = f := by
  classical
  have h1 : ∀ m : σ, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P) = 0 :=
    fun m => by simp
  have h2 : ∀ s, constantCoeff
      (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) = 0 := by
    intro s; cases s <;> simp
  rw [subst_comp_subst_apply (hasSubst_zero h1) (hasSubst_zero h2)]
  have : (fun m : σ => subst (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0))
      (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) = fun m => X m := by
    funext m; rw [subst_X (hasSubst_zero h2)]; rfl
  rw [this, subst_self]; rfl

lemma hasBoundedCoeffs_of_subst_inl {σ τ : Type} [Finite σ] [Finite τ] {f : MvPowerSeries σ P}
    (hf : IsBounded (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f)) :
    IsBounded f := by
  have h2 : ∀ s, constantCoeff
      (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) = 0 := by
    intro s; cases s <;> simp
  have h2i : ∀ s, IntegralityCondition (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) := by
    intro s; cases s
    · exact isIntegral_X _
    · exact isIntegral_zero
  rw [← subst_inl_left (τ := τ) f]; exact hasBoundedCoeffs_subst h2 h2i hf

lemma supNorm_map {σ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries σ P) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (MvPowerSeries.map g f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm; congr 1; funext I; rw [coeff_map, hg]

lemma hasBoundedCoeffs_map {σ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : MvPowerSeries σ P}
    (hf : IsBounded f) : IsBounded (MvPowerSeries.map g f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma subst_sum_smul {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha : HasSubst a)
    {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  rw [← coe_substAlgHom ha, map_sum]; simp only [map_smul]

lemma map_sum_smul {σ : Type} (g : P →+* P) {r : ℕ} (c : Fin r → P)
    (F : Fin r → MvPowerSeries σ P) :
    MvPowerSeries.map g (∑ s, c s • F s) = ∑ s, g (c s) • MvPowerSeries.map g (F s) := by
  rw [map_sum]; congr 1; funext s; rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}

def extendedIdeal (hb : LargeAction k P) : FieldExtensionData k P := { Q := P, big := hb, i := AlgHom.id k P, iso := fun _ => rfl }

lemma weierstrassDegree_comp {Φ : K →ₐ[k] GlobalFrames.series n P} {g₁ g₂ : P ≃ₐ[k] P} (h₁ : woundPresentation Φ g₁)
    (h₂ : woundPresentation Φ g₂) : woundPresentation Φ (g₁ * g₂) := by
  intro r c h
  simp only [AlgEquiv.mul_apply]
  rw [h₁ r (fun s => g₂ (c s)) h, h₂ r c h]

lemma isoOver_symm {M : Set P} {g : P ≃ₐ[k] P} (hg : IsIsoOver M g) : IsIsoOver M g.symm := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have := hg.1 (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  · rw [AlgEquiv.symm_apply_eq, hg.2 x hx]

lemma hasBoundedCoeffs_Phi (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (h : K) : IsBounded (T.Φ h) := by
  refine hasBoundedCoeffs_of_subst_inl (τ := Fin 0) ?_
  rw [← T.taylorExpansion_length h]
  exact ⟨_, T.taylorExpansion_le _⟩

lemma hasBoundedCoeffs_sum_Phi (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) {r : ℕ} (c : Fin r → P) (h : Fin r → K) :
    IsBounded (∑ s, c s • T.Φ (h s)) :=
  hasBoundedCoeffs_sum _ _ fun s _ => hasBoundedCoeffs_smul _ (hasBoundedCoeffs_Phi T (h s))

lemma action_id (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hb : LargeAction k P) {g : P ≃ₐ[k] P}
    (hg : IsIsoOver (Set.range η) g) : ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) P,
      (∀ m, IntegralityCondition (τ m) ∧ constantCoeff (τ m) = 0) ∧ ∀ h, subst τ (MvPowerSeries.map (g : P →+* P)
        (T.taylorExpansion ⟨η h, T.L_le h⟩)) = T.taylorExpansion ⟨η h, T.L_le h⟩ := by
  obtain ⟨τ, -, hτ, -, -, -, htay, -⟩ := T.act (extendedIdeal hb) g hg
  exact ⟨τ, hτ, fun h => htay h⟩

lemma weierstrassDegree_le_of_isoOver (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hb : LargeAction k P) {g : P ≃ₐ[k] P}
    (hg : IsIsoOver (Set.range η) g) {r : ℕ} (c : Fin r → P) (h : Fin r → K) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, g (c s) • T.Φ (h s)) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • T.Φ (h s)) := by
  obtain ⟨τ, hτ, htay'⟩ := action_id T hb hg
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hι : ∀ m : Fin n, constantCoeff (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) = 0 :=
    fun m => by simp
  set F := ∑ s, c s • T.Φ (h s)
  set F' := ∑ s, g (c s) • T.Φ (h s)
  have hF : IsBounded F := hasBoundedCoeffs_sum_Phi T c h
  have hF' : IsBounded F' := hasBoundedCoeffs_sum_Phi T (fun s => g (c s)) h
  have hSubstBounded : IsBounded (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F) :=
    hasBoundedCoeffs_subst hι (fun m => isIntegral_X _) hF
  have key : subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F' =
      subst τ (MvPowerSeries.map (g : P →+* P)
        (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F)) := by
    simp only [F, F', subst_sum_smul (hasSubst_zero hι), map_sum_smul, ← T.taylorExpansion_length]
    rw [subst_sum_smul (hasSubst_zero hτ0)]
    simp only [htay']
    rfl
  rw [← supNorm_subst_inl (τ := Fin 0) hF', key, ← supNorm_subst_inl (τ := Fin 0) hF,
    ← supNorm_map (g : P →+* P) hg.1 (subst _ F)]
  exact supNorm_subst_le hτ0 (fun m => (hτ m).1) (hasBoundedCoeffs_map _ hg.1 hSubstBounded)

lemma weierstrassDegree_of_isoOver (T : Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ReductionSetting p η n 0 j) (hb : LargeAction k P) {g : P ≃ₐ[k] P}
    (hg : IsIsoOver (Set.range η) g) : woundPresentation T.Φ g := by
  intro r c h
  refine le_antisymm (weierstrassDegree_le_of_isoOver T hb hg c h) ?_
  have := weierstrassDegree_le_of_isoOver T hb (isoOver_symm hg) (fun s => g (c s)) h
  simp only [AlgEquiv.symm_apply_apply] at this
  exact this

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.TranscendentalGenerator
