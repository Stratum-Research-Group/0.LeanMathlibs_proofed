import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.SeparableBasis
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

noncomputable def baseTranslation (S : AdditiveCurves.ChartPredatum p η t j) (y : AdditiveCurves.valuationVector n j → S.M) : Fin n → S.M := fun a =>
  if h : (a : ℕ) < j then ⟨t a, S.base_mem ⟨a, h⟩⟩ else y ⟨a, not_lt.1 h⟩

lemma translation_base (S : AdditiveCurves.ChartPredatum p η t j) (y : AdditiveCurves.valuationVector n j → S.M) (a : Fin n) (h : (a : ℕ) < j) :
    baseTranslation S y a = ⟨t a, S.base_mem ⟨a, h⟩⟩ := dif_pos h

lemma translation_eq (S : AdditiveCurves.ChartPredatum p η t j) (y : AdditiveCurves.valuationVector n j → S.M) (hj : j ≤ n) :
    baseTranslation S y = Sum.elim (fun m : AdditiveCurves.basisSet n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y ∘ splitEquiv hj := by
  funext a
  by_cases h : (a : ℕ) < j
  · simp [baseTranslation, splitEquiv, h]
  · simp [baseTranslation, splitEquiv, h]

lemma hasBoundedCoeffs_changeOfVariables (S : AdditiveCurves.ChartPredatum p η t j) (h : S.M) : IsBounded (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma inverse_eq (S : AdditiveCurves.ChartPredatum p η t j) (y : AdditiveCurves.valuationVector n j → S.M) (hj : j ≤ n) (m : Fin j) :
    AffineSemistableModels.beta S hj m = killCompl (baseEmbedding hj) (S.Φ (baseTranslation S y (baseEmbedding hj m))) := by
  unfold AffineSemistableModels.beta
  rw [valuationCoeff_zero, translation_base S y _ m.2]
  rfl

lemma hasBoundedCoeffs_inverse (S : AdditiveCurves.ChartPredatum p η t j) (hj : j ≤ n) (m : Fin j) : IsBounded (AffineSemistableModels.beta S hj m) := by
  refine ⟨‖(η.comp S.M.val) ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩‖, fun J => ?_⟩
  unfold AffineSemistableModels.beta
  exact S.vc.contr _ _

variable [IsUltrametricDist P]

theorem norm_constantCoeff_jacobian_inverse (hVC : valuationCompatibleFiber k p) (hFH : fiberHom k) (S : AdditiveCurves.ChartPredatum p η t j) (hj : j ≤ n)
    (hP : AdditiveCurves.LargeAction k P) (y : AdditiveCurves.valuationVector n j → S.M)
    (hy : IsRelativelySeparating (⊥ : IntermediateField k S.M)
      (Sum.elim (fun m : AdditiveCurves.basisSet n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y)) :
    GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian (AffineSemistableModels.beta S hj)) := by
  have hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y) := by
    rw [translation_eq S y hj]; exact isSeparable_comp hy _
  have hF : IsFibration (⊥ : IntermediateField k S.M) (baseTranslation S y) (η.comp S.M.val) S.Φ :=
    (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparableBasis_of_isSeparable hR)
  have hC := (hFH S.M P n ⊥ (baseTranslation S y) _ S.Φ hP hR hF).1
  let A : Matrix (Fin n) (Fin n) (GlobalFrames.series n P) := Matrix.of fun a b => pairing b (S.Φ (baseTranslation S y a))
  have hdet : GlobalFrames.jacobian (fun a => S.Φ (baseTranslation S y a)) = A.det := rfl
  have hz : ∀ a, (fun a : Fin n => (a : ℕ) < j) a → ∀ b, ¬ (fun a : Fin n => (a : ℕ) < j) b →
      A a b = 0 := by
    intro a ha b hb
    simp only [A, Matrix.of_apply]
    rw [translation_base S y a ha]
    exact partialDeriv_eq_zero_of_not_mem_vars (S.base ⟨a, ha⟩) hb
  rw [hdet, Matrix.twoBlockTriangular_det' A _ hz] at hC
  have hB1 : IsBounded (Matrix.toSquareBlockProp A (fun a => (a : ℕ) < j)).det :=
    hasBoundedCoeffs_det _ (fun a b => isBounded_pderiv (hasBoundedCoeffs_changeOfVariables S _) _)
  have hB2 : IsBounded (Matrix.toSquareBlockProp A (fun a => ¬ (a : ℕ) < j)).det :=
    hasBoundedCoeffs_det _ (fun a b => isBounded_pderiv (hasBoundedCoeffs_changeOfVariables S _) _)
  have h1 := norm_constantCoeff_mul hB1 hB2 hC
  have hjac : GlobalFrames.jacobian (AffineSemistableModels.beta S hj) =
      killCompl (baseEmbedding hj) (Matrix.toSquareBlockProp A (fun a => (a : ℕ) < j)).det := by
    rw [← Matrix.det_submatrix_equiv_self (baseEquiv hj), AlgHom.map_det]
    unfold GlobalFrames.jacobian
    congr 1
    ext a b
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.toSquareBlockProp_def, Matrix.toBlock_apply, A]
    rw [inverse_eq S y hj, partialDeriv_restrictToVars]
    rfl
  rw [hjac]
  exact norm_constantCoeff_restrictToVars hj h1

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
