import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints.DeterminantLifts
import Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.GroupInvariance
import Desingularization.FunctorialResolution.FormalTubes.TubeChartConditions
import Desingularization.FunctorialResolution.OrbitCongruences.Congruence
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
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

theorem tube_chart_compatible {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)
    (hρ : IsRepresentation S.ρ) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) {ι Λ : Type} [Fintype ι] [Fintype Λ]
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (d : ℕ)
    (hact : Desingularization.FunctorialResolution.VectorExtensionGroup.IsRationalAction (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M))
    (hch : Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover (extendedCoaction S.ρ hρ S.M) Ach ci cj hh)
    (hcf : ∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X)
    (hcov : ∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (Ach i))
    (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) (hER : S.EquivariantResolvingIdeal (extendedGammaData S.ρ hρ S.M) (extendedCoaction S.ρ hρ S.M) F Ach ci cj hh J)
    (hcoh : S.SupNormsCoherent Ach hco J)
    (θ : TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm →+* TA.embeddingData.completedChartPolynomials g Jm) (hθ : TA.embeddingData.IsTaylorShift S.tubeLevel S.innerBound S.M g Jm θ)
    {κ : Type u} [Field κ] [Algebra k κ] (hκ : IsAlgClosed κ) (ηC : TA.embeddingData.completedChartPolynomials g Jm →+* HahnRing κ) :
    letI : Algebra k (TA.embeddingData.fittingChartAt g Jm) :=
      ((algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
    letI : Algebra k (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) :=
      ((algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)).comp (algebraMap k (S.TubeRing i j))).toAlgebra
    letI : Algebra k (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm))) :=
      ((algebraMap (MvPolynomial S.FrameVariables (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm))
        (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))).comp
        (MvPolynomial.C.comp (algebraMap k (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))).toAlgebra
    ∀ (η₁ : TA.embeddingData.fittingChartAt g Jm →ₐ[k] HahnRing κ) (ξ : Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) →ₐ[k] HahnRing κ)
      (JB : Ideal (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))) (JS : Ideal (TA.embeddingData.fittingChartAt g Jm)),
      (∀ a, ηC (algebraMap (TA.embeddingData.chartPolynomials g Jm) (TA.embeddingData.completedChartPolynomials g Jm) (MvPolynomial.C a)) = η₁ a) →
      (∀ x, ξ (toAwayDeterminant S TA g Jm x) = correctedPoint TA.embeddingData θ ηC x) →
      0 < hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) → hahnNorm (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1 →
      (∀ (ξ : Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)) →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter)) →
                hahnNorm (ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter)) < 1 →
                ∀ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
                  (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
                    ξ (toAwayDeterminant S TA g Jm (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
                  (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (awayDeterminantVariables S TA g Jm (Sum.inl (i', j')))) →
                  S.frameParameterValue ξ₁ = ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inl ()))) →
                  (∀ l, S.aValues ξ₁ l = ξ (awayDeterminantVariables S TA g Jm (Sum.inr (Sum.inr l)))) →
                  S.tValue ξ₁ = ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter) →
                  S.xValues ξ₁ = Matrix.vecMul
                    (fun l => ξ (toAwayDeterminant S TA g Jm (algebraMap (ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))))
                    (S.groupMatrix ξ₁) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.pointValues ξ₁ v) ∧
                    setNorm ξ (↑JB : Set (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))) =
                      setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) →
      (∀ (η : TA.embeddingData.fittingChartAt g Jm →ₐ[k] HahnRing κ), 0 < hahnNorm (η (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) →
              hahnNorm (η (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) < 1 →
              ∀ P : Q.FibrePoint (HahnRing κ),
                (∀ s : Q.bigradedAlgebra, P.eval s = η (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s))) →
                ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                  (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                    y ⟨_, hv⟩ = S.basePointCoordinates P (η (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)) v) ∧
                  setNorm η (↑JS : Set (TA.embeddingData.fittingChartAt g Jm)) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) →
      setNorm ξ (↑JB : Set (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))) = setNorm η₁ (↑JS : Set (TA.embeddingData.fittingChartAt g Jm)) := by
  letI : Algebra k (TA.embeddingData.fittingChartAt g Jm) :=
    ((algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
  letI : Algebra k (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm) :=
    ((algebraMap (S.TubeRing i j) (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)).comp (algebraMap k (S.TubeRing i j))).toAlgebra
  letI : Algebra k (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm))) :=
    ((algebraMap (MvPolynomial S.FrameVariables (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm))
      (Localization.Away (S.frameDeterminant (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))).comp
      (MvPolynomial.C.comp (algebraMap k (TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm)))).toAlgebra
  intro η₁ ξ JB JS hC hξ ht0 ht1 hJB hJS
  have hk₁ : ∀ c : k, η₁.toRingHom (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm)
      (@algebraMap k (Q.Chart h₁ h₂) _ _ (JetSetup.chartAlgebra h₁ h₂) c)) = algebraMap k (HahnRing κ) c :=
    fun c => η₁.commutes c
  have hX := exists_liftPoint_of_tube S TA g Jm hθ ηC η₁.toRingHom ξ.toRingHom hC hk₁ hξ ht0 ht1
  refine hX.elim fun ξ₁ hξ₁ => ?_
  have eT : ξ (toAwayDeterminant S TA g Jm TA.embeddingData.parameter) = η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter) :=
    hξ₁.2.2.2.2.1.symm.trans hξ₁.2.2.2.2.2.2.1
  have hB := hJB ξ (by rw [eT]; exact ht0) (by rw [eT]; exact ht1) ξ₁ hξ₁.1 hξ₁.2.1 hξ₁.2.2.1 hξ₁.2.2.2.1
    hξ₁.2.2.2.2.1 hξ₁.2.2.2.2.2.1
  refine hB.elim fun i₀ hB' => hB'.elim fun y hy => ?_
  have hS := hJS η₁ ht0 ht1 (tubePoint S TA η₁.toRingHom) (fun s => rfl)
  refine hS.elim fun i₀' hS' => hS'.elim fun y' hy' => ?_
  have hO := Desingularization.FunctorialResolution.OrbitCongruences.orbit_congruence S (κ := κ) ξ₁ (tubePoint S TA η₁.toRingHom) hξ₁.2.2.2.2.2.2.2.1 hξ₁.2.2.2.2.2.2.2.2
  refine hO.elim fun g₀ hO1 => hO1.elim fun v hO2 => hO2.elim fun t₁ hO3 => hO3.elim fun tx hvv => ?_
  have hvv' : S.pointValues ξ₁ = S.actOnPoint g₀ 1 v t₁ tx
      (S.basePointCoordinates (tubePoint S TA η₁.toRingHom) (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter))) :=
    hvv.trans (congrArg (fun t => S.actOnPoint g₀ 1 v t₁ tx (S.basePointCoordinates (tubePoint S TA η₁.toRingHom) t)) hξ₁.2.2.2.2.2.2.1)
  have hgam := supNorm_sections_invariant_under_action S hρ F Ach ci cj hh J hact hch hcf hcov hco hER hcoh hκ i₀ i₀' y y'
    (S.basePointCoordinates (tubePoint S TA η₁.toRingHom) (η₁ (algebraMap (Q.Chart h₁ h₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter))) g₀ v t₁ tx
    (fun w => hy'.1 w (hco i₀' w)) (fun w => (hy.1 w (hco i₀ w)).trans (congrFun hvv' w)) ht0 ht1
  exact hy.2.trans ((congrArg (· ^ d) hgam).trans hy'.2.symm)

end

end Desingularization.FunctorialResolution.FormalTubes.ChartRegularity.TubePoints
