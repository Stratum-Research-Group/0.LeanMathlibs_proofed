import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.InvariantChartOfTorusDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.FrobeniusLiftBasePrime
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PolynomialWeightPieces
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorusQuotientDescent
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent

universe u

section

variable {Λ K K' K'' : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
  [Algebra K K'] [IsScalarTower Λ K K'] [Field K''] [Algebra Λ K'']
  [Algebra K K''] [Algebra K' K''] [IsScalarTower Λ K K''] [IsScalarTower Λ K' K''] [IsScalarTower K K' K'']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem not_isUnit_natCast {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {e mt : ℕ} {s : Fin e → Λ} {t : Fin mt → Λ}
    {φ : Λ →+* Λ} {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety Λ K 0} {N l : ℕ}
    {X' : FrameOverBase F₀ l K'} {X'' : FrameOverBase F₀ (l + 1) K''} {Nn Dd : IdealSheaf Λ K'} {r : ℕ} {T : K''} {Wp Vp : PointSpace Λ K''}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.TorusDescentHypotheses red s t φ V F₀ N l X' X'' Nn Dd r T Wp Vp) : ¬ IsUnit (p : Λ) := by
  obtain ⟨-, -, -, ⟨hp, -⟩, -⟩ := H
  have h := F₀.p_nonunit
  rw [hp] at h
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousNormalChart
