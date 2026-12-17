import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.BaseSections
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.FormalTubes.HahnNorm

noncomputable section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] JetSetup.chartAlgebra JetSetup.tubeRingAlgebra

theorem one_le_precision : 1 ≤ S.M := by
  have h := S.consts
  unfold FormalTubes.AdmissibleExponents at h
  omega

abbrev awayDeterminantMap {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) :
    MvPolynomial S.FrameVariables (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) →+* Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) :=
  algebraMap _ _

theorem isUnit_awayDeterminantMap_determinantPolynomial {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) :
    IsUnit (awayDeterminantMap S TA g Jm (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm))) := by
  exact IsLocalization.Away.algebraMap_isUnit _

abbrev toAwayDeterminant {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) :
    S.TubeRing i j →+* Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) :=
  (awayDeterminantMap S TA g Jm).comp (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))

abbrev awayDeterminantVariables {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) :
    S.FrameVariables → Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) := fun z =>
  awayDeterminantMap S TA g Jm (MvPolynomial.X z)

theorem isUnit_det_mul_of_isUnit_determinantPolynomial (B Λ : Type u) [CommRing B] [CommRing Λ] (φ : MvPolynomial S.FrameVariables B →+* Λ)
    (hu : IsUnit (φ (S.frameDeterminant B))) :
    IsUnit ((Matrix.of fun a b => φ (MvPolynomial.X (Sum.inl (a, b)))).det * φ (MvPolynomial.X (Sum.inr (Sum.inl ())))) := by
  have h : φ (S.frameDeterminant B) =
      (Matrix.of fun a b => φ (MvPolynomial.X (Sum.inl (a, b)))).det * φ (MvPolynomial.X (Sum.inr (Sum.inl ()))) := by
    unfold JetSetup.frameDeterminant
    rw [map_mul, RingHom.map_det]
    rfl
  rw [← h]
  exact hu

variable {κ : Type u} [Field κ] [Algebra k κ]

theorem liftPoint_spec (σ0 : powerSubalgebra k Q.baseIdeal q →+* HahnRing κ) (hk : ∀ c : k, σ0 (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k (HahnRing κ) c)
    (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) (HahnRing κ)) (l : HahnRing κ) (hu : IsUnit (l * G.det * σ0 S.f))
    (t : HahnRing κ) (a : Fin S.L → HahnRing κ) (x : Fin S.jetData.rank → HahnRing κ) :
    ∃ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ, (∀ c, S.baseMap ξ₁ c = σ0 c) ∧ S.groupMatrix ξ₁ = G ∧ S.frameParameterValue ξ₁ = l ∧
      (∀ i, S.aValues ξ₁ i = a i) ∧ S.tValue ξ₁ = t ∧ S.xValues ξ₁ = x := by
  exact ⟨liftPoint S σ0 hk G l hu t a x, sectionCoordinate_liftPoint S σ0 hk G l hu t a x,
    matrixCoordinate_liftPoint S σ0 hk G l hu t a x, scalarCoordinate_liftPoint S σ0 hk G l hu t a x,
    affineCoordinate_liftPoint S σ0 hk G l hu t a x, parameter_liftPoint S σ0 hk G l hu t a x,
    jetCoordinate_liftPoint S σ0 hk G l hu t a x⟩

theorem exists_liftPoint_of_tube {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    {θ : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.completedChartPolynomials g Jm} (hθ : TA.embeddingData.IsTaylorShift S.tubeLevel S.innerBound S.M g Jm θ)
    (ηC : TA.embeddingData.completedChartPolynomials g Jm →+* HahnRing κ) (η₁ : TA.embeddingData.fittingChartAt g Jm →+* HahnRing κ)
    (ξ : Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) →+* HahnRing κ)
    (hC : ∀ a, ηC (algebraMap (TA.embeddingData.chartPolynomials g Jm) (TA.embeddingData.completedChartPolynomials g Jm) (MvPolynomial.C a)) = η₁ a)
    (hk₁ : ∀ c : k, η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
      (@algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c)) = algebraMap k (HahnRing κ) c)
    (hξ : ∀ x, ξ (toAwayDeterminant S TA g Jm x) = correctedPoint TA.embeddingData θ ηC x)
    (ht0 : 0 < hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)))
    (ht1 : hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1) :
    ∃ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
      (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
        ξ (toAwayDeterminant S TA g Jm (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) ∧
      (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (awayDeterminantVariables S TA g Jm (Sum.inl (i', j')))) ∧
      S.frameParameterValue ξ₁ = ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inl ()))) ∧
      (∀ l, S.aValues ξ₁ l = ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inr l)))) ∧
      S.tValue ξ₁ = ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter) ∧
      S.xValues ξ₁ = Matrix.vecMul
        (fun l => ξ (toAwayDeterminant S TA g Jm (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))))
        (S.groupMatrix ξ₁) ∧
      S.tValue ξ₁ = η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter) ∧
      S.IsGoodPoint (tubePoint S TA η₁) (S.tValue ξ₁) ∧
      S.jetDistance (S.arcCoordinates ξ₁) (S.formalPointCoordinates (tubePoint S TA η₁)) (S.arcSectionValues ξ₁) (S.formalPointSectionValues (tubePoint S TA η₁)) ≤ hahnNorm (S.tValue ξ₁) ^ S.M := by
  have hk := baseSection_algebraMap S TA hθ hC hk₁
  have hdet : IsUnit ((Matrix.of fun i' j' => ξ (awayDeterminantVariables S TA g Jm (Sum.inl (i', j')))).det *
      ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inl ())))) :=
    isUnit_det_mul_of_isUnit_determinantPolynomial S _ _ (ξ.comp (awayDeterminantMap S TA g Jm))
      ((isUnit_awayDeterminantMap_determinantPolynomial S TA g Jm).map ξ)
  have hG := isUnit_of_mul_isUnit_left hdet
  have hl := isUnit_of_mul_isUnit_right hdet
  have hf := isUnit_baseSection S TA hθ hC ht1
  have hu : IsUnit (ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inl ()))) *
      (Matrix.of fun i' j' => ξ (awayDeterminantVariables S TA g Jm (Sum.inl (i', j')))).det * baseSection S TA θ ηC S.f) :=
    (hl.mul hG).mul hf
  have hsp := liftPoint_spec S (baseSection S TA θ ηC) hk _ _ hu
    (ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter))
    (fun l' => ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inr l'))))
    (Matrix.vecMul (jetValues S TA θ ηC) (Matrix.of fun i' j' => ξ (awayDeterminantVariables S TA g Jm (Sum.inl (i', j')))))
  obtain ⟨ξ₁, h1, h2, h3, h4, h5, h6⟩ := hsp
  have hT : S.tValue ξ₁ = η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter) :=
    h5.trans ((hξ _).trans (correctedPoint_parameter TA.embeddingData hθ hC))
  have key : ∀ c, baseSection S TA θ ηC c = correctedPoint TA.embeddingData θ ηC
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)) := fun _ => rfl
  have hjv : jetValues S TA θ ηC = fun l' => ξ (toAwayDeterminant S TA g Jm
      (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l')))) :=
    funext fun _ => (hξ _).symm
  refine ⟨ξ₁, fun c => (h1 c).trans ((key c).trans (hξ _).symm),
    fun i' j' => (congrFun (congrFun h2 i') j').trans (Matrix.of_apply _ _ _), h3, h4, h5,
    h6.trans (congrArg₂ Matrix.vecMul hjv h2.symm), hT, ?_, ?_⟩
  · exact (congrArg (fun t => S.IsGoodPoint (tubePoint S TA η₁) t) hT).mpr (tubePoint_good S TA hk₁ ht0 ht1)
  · exact (pointDistance_le S TA hθ hC (fun _ => rfl) ξ₁ _ hG h2 h6 h1 ht1 (one_le_precision S)).trans_eq (congrArg (fun t => hahnNorm t ^ S.M) hT.symm)

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
