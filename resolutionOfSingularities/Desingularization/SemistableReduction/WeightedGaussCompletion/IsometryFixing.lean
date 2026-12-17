import Desingularization.SemistableReduction.WeightedGaussCompletion.EvaluationNorm
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma subst_elim_subst_X_inl {σ τ : Type} [Finite σ] [Finite τ] (f : MvPowerSeries σ P) :
    subst (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0))
      (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f) = f := by
  classical
  have h1 : ∀ m : σ, constantCoeff (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P) = 0 := fun m => by simp
  have h2 : ∀ s, constantCoeff (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) = 0 := by
    intro s; cases s <;> simp
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero h1) (hasSubst_of_constantCoeff_eq_zero h2)]
  have : (fun m : σ => subst (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0))
      (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) = fun m => X m := by
    funext m; rw [subst_X (hasSubst_of_constantCoeff_eq_zero h2)]; rfl
  rw [this, subst_self]; rfl

lemma isBounded_of_isBounded_subst_X_inl {σ τ : Type} [Finite σ] [Finite τ] {f : MvPowerSeries σ P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (X (Sum.inl m) : MvPowerSeries (σ ⊕ τ) P)) f)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  have h2 : ∀ s, constantCoeff (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) = 0 := by
    intro s; cases s <;> simp
  have h2i : ∀ s, CoeffsNormLeOne (Sum.elim (fun m => (X m : MvPowerSeries σ P)) (fun _ : τ => 0) s) := by
    intro s; cases s
    · exact coeffsNormLeOne_X _
    · exact coeffsNormLeOne_zero
  rw [← subst_elim_subst_X_inl (τ := τ) f]; exact isBdd_subst h2 h2i hf

lemma supNorm_map {σ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; congr 1; funext I; rw [coeff_map, hg]

lemma isBounded_map_of_norm_eq {σ : Type} (g : P →+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (MvPowerSeries.map g f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_map, hg]; exact hC I⟩

lemma subst_sum_smul {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ P} (ha : HasSubst a) {r : ℕ}
    (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  rw [← coe_substAlgHom ha, map_sum]; simp only [map_smul]

lemma map_sum_smul {σ : Type} (g : P →+* P) {r : ℕ} (c : Fin r → P) (F : Fin r → MvPowerSeries σ P) :
    MvPowerSeries.map g (∑ s, c s • F s) = ∑ s, g (c s) • MvPowerSeries.map g (F s) := by
  rw [map_sum]; congr 1; funext s; rw [smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}

def refl (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) : BigIsometricExtension k P := { Q := P, big := hb, i := AlgHom.id k P, iso := fun _ => rfl }

lemma preservesSupNorm_mul {Φ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {g₁ g₂ : P ≃ₐ[k] P} (h₁ : PreservesSupNorm Φ g₁) (h₂ : PreservesSupNorm Φ g₂) :
    PreservesSupNorm Φ (g₁ * g₂) := by
  intro r c h
  simp only [AlgEquiv.mul_apply]
  rw [h₁ r (fun s => g₂ (c s)) h, h₂ r c h]

lemma isIsometryFixing_symm {M : Set P} {g : P ≃ₐ[k] P} (hg : IsIsometryFixing M g) : IsIsometryFixing M g.symm := by
  refine ⟨fun x => ?_, fun x hx => ?_⟩
  · have := hg.1 (g.symm x); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  · rw [AlgEquiv.symm_apply_eq, hg.2 x hx]

lemma isBounded_tangent (T : TangentSetting p η n 0 j) (h : K) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.Φ h) := by
  refine isBounded_of_isBounded_subst_X_inl (τ := Fin 0) ?_
  rw [← T.taylor_map_eq_subst h]
  exact ⟨_, T.norm_coeff_taylor_le _⟩

lemma isBounded_sum_smul_tangent (T : TangentSetting p η n 0 j) {r : ℕ} (c : Fin r → P) (h : Fin r → K) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • T.Φ (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (isBounded_tangent T (h s))

lemma exists_subst_map_taylor_eq_of_isIsometryFixing (T : TangentSetting p η n 0 j) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {g : P ≃ₐ[k] P}
    (hg : IsIsometryFixing (Set.range η) g) : ∃ τ : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n ⊕ Fin 0) P,
      (∀ m, CoeffsNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧ ∀ h, subst τ (MvPowerSeries.map (g : P →+* P)
        (T.taylor ⟨η h, T.L_le h⟩)) = T.taylor ⟨η h, T.L_le h⟩ := by
  obtain ⟨τ, -, hτ, -, -, -, htay, -⟩ := T.act (refl hb) g hg
  exact ⟨τ, hτ, fun h => htay h⟩

lemma supNorm_sum_smul_map_le_of_isIsometryFixing (T : TangentSetting p η n 0 j) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {g : P ≃ₐ[k] P}
    (hg : IsIsometryFixing (Set.range η) g) {r : ℕ} (c : Fin r → P) (h : Fin r → K) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • T.Φ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • T.Φ (h s)) := by
  obtain ⟨τ, hτ, htay'⟩ := exists_subst_map_taylor_eq_of_isIsometryFixing T hb hg
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have hι : ∀ m : Fin n, constantCoeff (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) = 0 :=
    fun m => by simp
  set F := ∑ s, c s • T.Φ (h s)
  set F' := ∑ s, g (c s) • T.Φ (h s)
  have hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F := isBounded_sum_smul_tangent T c h
  have hF' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F' := isBounded_sum_smul_tangent T (fun s => g (c s)) h
  have hSubstBounded : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F) :=
    isBdd_subst hι (fun m => coeffsNormLeOne_X _) hF
  have key : subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F' =
      subst τ (MvPowerSeries.map (g : P →+* P)
        (subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P)) F)) := by
    simp only [F, F', subst_sum_smul (hasSubst_of_constantCoeff_eq_zero hι), map_sum_smul, ← T.taylor_map_eq_subst]
    rw [subst_sum_smul (hasSubst_of_constantCoeff_eq_zero hτ0)]
    simp only [htay']
    rfl
  rw [← supNorm_subst_X_inl (τ := Fin 0) hF', key, ← supNorm_subst_X_inl (τ := Fin 0) hF,
    ← supNorm_map (g : P →+* P) hg.1 (subst _ F)]
  exact supNorm_subst_le hτ0 (fun m => (hτ m).1) (isBounded_map_of_norm_eq _ hg.1 hSubstBounded)

lemma preservesSupNorm_of_isIsometryFixing (T : TangentSetting p η n 0 j) (hb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {g : P ≃ₐ[k] P}
    (hg : IsIsometryFixing (Set.range η) g) : PreservesSupNorm T.Φ g := by
  intro r c h
  refine le_antisymm (supNorm_sum_smul_map_le_of_isIsometryFixing T hb hg c h) ?_
  have := supNorm_sum_smul_map_le_of_isIsometryFixing T hb (isIsometryFixing_symm hg) (fun s => g (c s)) h
  simp only [AlgEquiv.symm_apply_apply] at this
  exact this

end
end Desingularization.SemistableReduction.AdditivePolynomials.GaussPointIsometry
