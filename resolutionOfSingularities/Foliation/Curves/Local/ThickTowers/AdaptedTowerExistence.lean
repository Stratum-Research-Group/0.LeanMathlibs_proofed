import Foliation.Curves.Local.ThickTowers.StandardSettingFacts
import Foliation.Curves.Local.ThickTowers.ChartWithScaledDerivation
import Foliation.Curves.Local.ThickTowers.AdaptedTowerExists

universe u

namespace Foliation.Curves.Local.ThickTowers

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_chart_scaled_derivation_mem_lattice (K : IntermediateField k Ω) (F : MonomialFrame K) : ExistsChartDerivationMonomialMultiple K F := fun h =>
  exists_chart_scaled_mem_logDerivations (chartFacts_of_std K F h) h

theorem exists_isAdapted_adaptedTowerData_of_std (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F)
    (D : Derivation k Ω Ω) (hDD : D ∈ Derivations.boundedDerivations k Ω) (hD0 : D ≠ 0) (hDK : ∀ x ∈ completionIn K, D x ∈ completionIn K)
    (φ : ℝ) (hφ : derivationOrder D = φ) (hcase0 : derivationOrderOn (frameFieldAlgClosure F) (fun x => D x) = φ → φ = 0) :
    ∃ A : AdaptedTowerData F D, IsAdaptedTower A ∧ A.φ = φ :=
  exists_adaptedTowerData_isAdapted_phi_eq h (chartFacts_of_std K F h) (omegaFacts_of_std K F h) D hDD hD0 hDK φ hφ hcase0

end Foliation.Curves.Local.ThickTowers
