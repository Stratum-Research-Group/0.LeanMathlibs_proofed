import Foliation.AllRanks.Local.Slicing.LiftedParametersChart

set_option linter.style.longLine false
set_option linter.unusedVariables false

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsSliceLifts : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∃ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl

def ExistsLiftedParameters : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D1 : ℕ, ∀ D0 N : ℕ, D1 ≤ D0 → D0 ≤ N →
    ∃ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
      Q.IsLiftedParameters N (N + 1 - D0) xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF

theorem liftedChart_of_existsSliceLifts_of_existsLiftedParameters (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) (hA : ExistsSliceLifts k Ω) (hE : ExistsLiftedParameters k Ω) :
    LiftedParametersExist k Ω := by
  intro n ρ E _ _ D P Q hQ
  refine ⟨hA n ρ E D P Q hQ, ?_⟩
  intro xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D0, hD0, hB⟩ := exists_level_isLiftedParameters_liftedChart Q hN hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D1, hD1⟩ := hE n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨max D0 D1, fun N hN' => hD1 (max D0 D1) N (le_max_right _ _) hN', ?_⟩
  intro N m hm1 hm2 xt xtt ttF yt atF newF hnp
  exact hB (max D0 D1) N m (le_max_left _ _) hm1 hm2 xt xtt ttF yt atF newF hnp

end Foliation.AllRanks.Local.Slicing
