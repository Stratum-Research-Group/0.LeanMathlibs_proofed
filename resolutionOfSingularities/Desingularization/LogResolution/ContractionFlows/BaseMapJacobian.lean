import Desingularization.LogResolution.ContractionFlows.RelativePBasisSeparability
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

noncomputable def modelBasis (S : AlgClosedValuedFields.TangentModelData p η t j) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M) : Fin n → S.M := fun a =>
  if h : (a : ℕ) < j then ⟨t a, S.base_mem ⟨a, h⟩⟩ else y ⟨a, not_lt.1 h⟩

lemma modelBasis_of_lt (S : AlgClosedValuedFields.TangentModelData p η t j) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M) (a : Fin n) (h : (a : ℕ) < j) :
    modelBasis S y a = ⟨t a, S.base_mem ⟨a, h⟩⟩ := dif_pos h

lemma modelBasis_eq (S : AlgClosedValuedFields.TangentModelData p η t j) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M) (hj : j ≤ n) :
    modelBasis S y = Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y ∘ baseSumVerticalEquiv hj := by
  funext a
  by_cases h : (a : ℕ) < j
  · simp [modelBasis, baseSumVerticalEquiv, h]
  · simp [modelBasis, baseSumVerticalEquiv, h]

lemma hasBoundedCoeffs_seriesMap (S : AlgClosedValuedFields.TangentModelData p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨_, S.vc.contr h⟩

lemma baseMap_eq (S : AlgClosedValuedFields.TangentModelData p η t j) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M) (hj : j ≤ n) (m : Fin j) :
    DeckTransformations.baseMap S hj m = killCompl (baseEmbedding hj) (S.Φ (modelBasis S y (baseEmbedding hj m))) := by
  unfold DeckTransformations.baseMap
  rw [fiberCoeff_zero, modelBasis_of_lt S y _ m.2]
  rfl

lemma hasBoundedCoeffs_baseMap (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (DeckTransformations.baseMap S hj m) := by
  refine ⟨‖(η.comp S.M.val) ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩‖, fun J => ?_⟩
  unfold DeckTransformations.baseMap
  exact S.vc.contr _ _

variable [IsUltrametricDist P]

theorem hasConstantNorm_jacobian_baseMap [PerfectField k] (hVC : VirtualCoordinatesIsFiberSystem k p) (hFH : FiberSystemHomogeneous k) (S : AlgClosedValuedFields.TangentModelData p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hSm : DeckTransformations.CardLtResidueField (Set.range η)) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hy : IsRelativePBasis (⊥ : IntermediateField k S.M)
      (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj)) := by
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]; exact isRelativePBasis_comp_equiv hy _
  have hSm' := Desingularization.LogResolution.ArtinSchreierFlows.PBasisCardinalRange.cardLtResidueField_range_comp η S.M.val hSm
  have hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ :=
    (hVC S.M P n _ S.Φ S.vc hSm').1 _ (isSeparatingBasis_of_isRelativePBasis_bot hR)
  have hC := (hFH S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF hSm').1
  let A : Matrix (Fin n) (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (S.Φ (modelBasis S y a))
  have hdet : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => S.Φ (modelBasis S y a)) = A.det := rfl
  have hz : ∀ a, (fun a : Fin n => (a : ℕ) < j) a → ∀ b, ¬ (fun a : Fin n => (a : ℕ) < j) b →
      A a b = 0 := by
    intro a ha b hb
    simp only [A, Matrix.of_apply]
    rw [modelBasis_of_lt S y a ha]
    exact formalPartialDeriv_eq_zero_of_varsSubset (S.base ⟨a, ha⟩) hb
  rw [hdet, Matrix.twoBlockTriangular_det' A _ hz] at hC
  have hB1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Matrix.toSquareBlockProp A (fun a => (a : ℕ) < j)).det :=
    hasBoundedCoeffs_det _ (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_seriesMap S _) _)
  have hB2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Matrix.toSquareBlockProp A (fun a => ¬ (a : ℕ) < j)).det :=
    hasBoundedCoeffs_det _ (fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hasBoundedCoeffs_seriesMap S _) _)
  have h1 := hasConstantNorm_left_of_mul hB1 hB2 hC
  have hjac : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (DeckTransformations.baseMap S hj) =
      killCompl (baseEmbedding hj) (Matrix.toSquareBlockProp A (fun a => (a : ℕ) < j)).det := by
    rw [← Matrix.det_submatrix_equiv_self (baseIndexEquiv hj), AlgHom.map_det]
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    congr 1
    ext a b
    simp only [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
      Matrix.toSquareBlockProp_def, Matrix.toBlock_apply, A]
    rw [baseMap_eq S y hj, formalPartialDeriv_killCompl]
    rfl
  rw [hjac]
  exact hasConstantNorm_killCompl hj h1

end

end Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation
