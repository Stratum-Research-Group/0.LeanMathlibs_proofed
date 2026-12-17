import Foliation.AllRanks.Local.TowerCharts.ChartConclusionParts

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def RationalChartSetting (n ρ : ℕ) (D : UniformizationData k Ω E) (C : RationalChart D) : Prop :=
  D.IsValidWithoutGoodOrDensity n ρ ∧ D.StandingConventions ∧ C.IsOfRationalType

theorem rationalChartSetting_of_dense {n ρ : ℕ} {D : UniformizationData k Ω E} {C : RationalChart D} (h : RationalChartSettingDense n ρ D C) : RationalChartSetting n ρ D C :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩

end

def GaloisTowerAndActionHolds : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSetting n ρ D C → GaloisTowerAndAction D C

def IntegralPartEtaleRegularHolds : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSetting n ρ D C → IntegralPartEtaleRegular D C

def InertiaFixingBoundaryTrivialHolds : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSetting n ρ D C → InertiaFixingBoundaryTrivial D C

def NormalizedPartWeakDataHolds : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ) (C : RationalChart D), RationalChartSetting n ρ D C →
  ∀ O₁ : Subalgebra k E, (O₁ : Set E) = (C.S : Set E) ∩ D.K →
    C.S = RationalChart.localizationAway ((integralClosure O₁ E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet →
    RegularLocalizationOfNormalization D C O₁

def ExistsChartWithoutFrameWithoutDensity (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutGoodOrDensity n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType →
  ∀ (AK : Subalgebra k D.K) (w : SeminormPoint k D.K), IsLinkedToModel D (spec AK) AK w →
    ChartConclusions D C (spec AK) AK w (fun W₁ => ∃ J : IdealSheaf k D.K, IsCoherentIdeal (spec AK) J ∧ W₁ = normalizedBlowup (spec AK) J)

theorem chartConclusionsHoldWithoutFrame_of_withoutDensity {n ρ : ℕ} (h : ExistsChartWithoutFrameWithoutDensity.{u} n ρ) : Statement.ChartConclusionsHoldWithoutFrame.{u} n ρ :=
  h

theorem galoisTowerAndActionHoldsDense_of_holds (h : GaloisTowerAndActionHolds.{u}) : GaloisTowerAndActionHoldsDense.{u} :=
  fun k Ω E _ _ _ _ _ _ _ D n ρ C hH => h k Ω E D n ρ C (rationalChartSetting_of_dense hH)
theorem integralPartEtaleRegularHoldsDense_of_holds (h : IntegralPartEtaleRegularHolds.{u}) : IntegralPartEtaleRegularHoldsDense.{u} :=
  fun k Ω E _ _ _ _ _ _ _ D n ρ C hH => h k Ω E D n ρ C (rationalChartSetting_of_dense hH)
theorem inertiaFixingBoundaryTrivialHoldsDense_of_holds (h : InertiaFixingBoundaryTrivialHolds.{u}) : InertiaFixingBoundaryTrivialHoldsDense.{u} :=
  fun k Ω E _ _ _ _ _ _ _ D n ρ C hH => h k Ω E D n ρ C (rationalChartSetting_of_dense hH)
theorem regularLocalizationOfNormalizationHoldsDense_of_holds (h : NormalizedPartWeakDataHolds.{u}) : RegularLocalizationOfNormalizationHoldsDense.{u} :=
  fun k Ω E _ _ _ _ _ _ _ D n ρ C hH => h k Ω E D n ρ C (rationalChartSetting_of_dense hH)

end Foliation.AllRanks.Local.TowerCharts
