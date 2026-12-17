import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.FunctorialResolution.FormalTubes.NormalCharts.FiniteTypeNormal
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

attribute [local instance] Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

def boundedValuationSet {k R : Type u} [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop) : Set R :=
  {f | ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r, Bd κ η r → hahnNorm (η f) ≤ r}

def ValuationBoundGluing : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] HahnRing κ) → ℝ → Prop),
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
      0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r') →
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
        (Φ : Localization.Away u ≃+* Localization.Away u₁),
        u ∉ 𝔭 ∧ IsNoetherianRing A₁ ∧ IsIntegrallyClosed A₁ ∧ Algebra.FiniteType k A₁ ∧
        t₁ ∈ nonZeroDivisors A₁ ∧
        (∀ c : k, Φ (algebraMap R _ (algebraMap k R c)) = algebraMap A₁ _ (algebraMap k A₁ c)) ∧
        Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧ t₁ ^ N ∈ JS ∧ NormalizedBlowupRegularOver JS t₁ ∧
        ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : R →ₐ[k] HahnRing κ) (η₁ : A₁ →ₐ[k] HahnRing κ)
          (hu : IsUnit ((η : R →+* HahnRing κ) u)),
          (∀ a : A₁, η₁ a = IsLocalization.Away.lift u hu (Φ.symm (algebraMap A₁ _ a))) →
          0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ setNorm η₁ (JS : Set A₁) = r) →
    NormalizedBlowupRegularOver (Ideal.span (boundedValuationSet t Bd)) t ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] HahnRing κ,
        0 < hahnNorm (η t) → hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ setNorm η (boundedValuationSet t Bd) = r

def TubeChartLocalization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K], Algebra.FiniteType k A → IsReduced A →
    ∀ (𝔠 IS : Ideal A) (Q : BigradedData A K) (q m : ℕ) [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m) (T6 : S.TubeCover)
    (s : Finset ℕ) (e : ℕ → K), IsReesData Q 𝔠 IS → IsDimensionDecomposition k Q s e →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    ∀ j₀ ∈ weightedFittingIdeal k Q h₁ h₂ s e,
      let R := _root_.Desingularization.FunctorialResolution.normalizedBlowupChart (weightedFittingIdeal k Q h₁ h₂ s e) j₀
      let toR : Q.bigradedAlgebra →+* R := (algebraMap (Q.Chart h₁ h₂) R).comp (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂))
      ∀ 𝔭 : Ideal R, 𝔭.IsPrime → algebraMap (Q.Chart h₁ h₂) R (Q.chartParameter h₁ h₂) ∈ 𝔭 →
      ∃ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (w₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (w₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj w₁ w₂
        ∃ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords) (_ : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) (u : R)
          (u₁ : TA.embeddingData.fittingChartAt g Jm) (Φ : Localization.Away u ≃+* Localization.Away u₁),
          u ∉ 𝔭 ∧
          (∀ x : Q.bigradedAlgebra, Φ (algebraMap R (Localization.Away u) (toR x)) =
            algebraMap (TA.embeddingData.fittingChartAt g Jm) (Localization.Away u₁)
              (algebraMap (Q.Chart w₁ w₂) (TA.embeddingData.fittingChartAt g Jm) (algebraMap Q.bigradedAlgebra (Q.Chart w₁ w₂) x))) ∧
          Φ (algebraMap R (Localization.Away u) (algebraMap (Q.Chart h₁ h₂) R (Q.chartParameter h₁ h₂))) =
            algebraMap (TA.embeddingData.fittingChartAt g Jm) (Localization.Away u₁) (algebraMap (Q.Chart w₁ w₂) (TA.embeddingData.fittingChartAt g Jm) TA.fiberData.parameter)

end

end Desingularization.FunctorialResolution.ChainConstruction
