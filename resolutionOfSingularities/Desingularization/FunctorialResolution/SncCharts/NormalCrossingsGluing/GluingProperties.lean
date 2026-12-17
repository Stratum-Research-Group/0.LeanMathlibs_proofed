import Desingularization.FunctorialResolution.BlowupChartFiniteness.Conditions
import Desingularization.FunctorialResolution.ChainConstruction.RegularChartConditions
import Desingularization.FunctorialResolution.ChainConstruction.ValuationBounds
import Desingularization.FunctorialResolution.ChainConstruction.ValuativeChartConditions
import Desingularization.FunctorialResolution.FormalTubes.ArcConditions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.TubeChartProperties
namespace Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
universe u

section

noncomputable section

section

attribute [local instance] _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.chartAlgebra _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.tubeRingAlgebra

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.IsNormalCrossingsValuativeChart {k R : Type u} [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) → ℝ → Prop) {A₁ : Type u} [CommRing A₁]
    [Algebra k A₁] (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
    (Φ : Localization.Away u ≃+* Localization.Away u₁) : Prop :=
  IsNoetherianRing A₁ ∧ IsIntegrallyClosed A₁ ∧ Algebra.FiniteType k A₁ ∧ t₁ ∈ nonZeroDivisors A₁ ∧
    (∀ c : k, Φ (algebraMap R _ (algebraMap k R c)) = algebraMap A₁ _ (algebraMap k A₁ c)) ∧
    Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧ t₁ ^ N ∈ JS ∧ _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS t₁ ∧
    ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (η₁ : A₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
      (hu : IsUnit ((η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) u)),
      (∀ a : A₁, η₁ a = IsLocalization.Away.lift u hu (Φ.symm (algebraMap A₁ _ a))) →
      0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ _root_.Desingularization.FunctorialResolution.setNorm η₁ (JS : Set A₁) = r

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.ValuativeGluingOfNormalCrossings : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R] (t : R)
    (Bd : ∀ (κ : Type u) [Field κ] [Algebra k κ], (R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) → ℝ → Prop),
    (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
      0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) < 1 → ∀ r r', Bd κ η r → Bd κ η r' → r = r') →
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (_ : Algebra k A₁) (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u : R) (u₁ : A₁)
        (Φ : Localization.Away u ≃+* Localization.Away u₁),
        u ∉ 𝔭 ∧ IsNoetherianRing A₁ ∧ IsIntegrallyClosed A₁ ∧ Algebra.FiniteType k A₁ ∧
        t₁ ∈ nonZeroDivisors A₁ ∧
        (∀ c : k, Φ (algebraMap R _ (algebraMap k R c)) = algebraMap A₁ _ (algebraMap k A₁ c)) ∧
        Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧ t₁ ^ N ∈ JS ∧ _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS t₁ ∧
        ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) (η₁ : A₁ →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ)
          (hu : IsUnit ((η : R →+* _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ) u)),
          (∀ a : A₁, η₁ a = IsLocalization.Away.lift u hu (Φ.symm (algebraMap A₁ _ a))) →
          0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ _root_.Desingularization.FunctorialResolution.setNorm η₁ (JS : Set A₁) = r) →
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (Ideal.span (_root_.Desingularization.FunctorialResolution.ChainConstruction.boundedValuationSet t Bd)) t ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ η : R →ₐ[k] _root_.Desingularization.FunctorialResolution.FormalTubes.HahnRing κ,
        0 < _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) → _root_.Desingularization.FunctorialResolution.FormalTubes.hahnNorm (η t) < 1 → ∃ r, Bd κ η r ∧ _root_.Desingularization.FunctorialResolution.setNorm η (_root_.Desingularization.FunctorialResolution.ChainConstruction.boundedValuationSet t Bd) = r

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsIntegralClosure : Prop :=
  ∀ (A₁ : Type u) [CommRing A₁] (t₁ : A₁) (JS : Ideal A₁) (N : ℕ) (u₁ : A₁), IsNoetherianRing A₁ →
    IsIntegrallyClosed A₁ → t₁ ∈ nonZeroDivisors A₁ → t₁ ^ N ∈ JS → _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup JS t₁ →
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup (Ideal.span (_root_.Desingularization.FunctorialResolution.FormalTubes.integralClosureOfIdeal (Ideal.map (algebraMap A₁ (Localization.Away u₁)) JS)))
      (algebraMap A₁ (Localization.Away u₁) t₁)

def _root_.Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.NormalCrossingsLocalGluing : Prop :=
  ∀ (R : Type u) [CommRing R] (t : R) (J : Ideal R),
    (∀ 𝔭 : Ideal R, 𝔭.IsPrime → t ∈ 𝔭 →
      ∃ (A₁ : Type u) (_ : CommRing A₁) (t₁ : A₁) (u : R) (u₁ : A₁) (Φ : Localization.Away u ≃+* Localization.Away u₁)
        (J₁ : Ideal (Localization.Away u₁)), u ∉ 𝔭 ∧ Φ (algebraMap R _ t) = algebraMap A₁ _ t₁ ∧
        Ideal.map (Φ : Localization.Away u →+* Localization.Away u₁) (Ideal.map (algebraMap R _) J) = J₁ ∧
        _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J₁ (algebraMap A₁ _ t₁)) →
    _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.HasNormalCrossingsOnNormalizedBlowup J t

end

end

end

end Desingularization.FunctorialResolution.SncCharts.NormalCrossingsGluing.GluingProperties
