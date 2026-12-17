import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.EtaleIntegralElements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CharacterMonomials
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.EtalenessOverLogCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodChartOfUnramifiedOverMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem monoidTermAlgebra_fg (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {r c d : ℕ} (e : Fin r → Kˣ) {Q : Set (k × (Fin r → ℤ))} (hQ : IsPolytopeMonoid vk Q) (y : Fin c → K)
    (W : Fin d → K) : (monoidTermAlgebra (vk := vk) e Q y W).FG := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monoidTermAlgebra_fg hM1 e hQ y W

theorem isAffineChart_and_isEtaleInclusion_of_formallyUnramified (hUE : EtaleOfFormallyUnramifiedInjective vk) (P A : Subalgebra vk.integer K) (h : P ≤ A) [IsIntegrallyClosed P] (hPfg : P.FG)
    (hAfg : A.FG) (hfrac : IsFractionSubalgebra A) (hU : (Subalgebra.inclusion h).toRingHom.FormallyUnramified) :
    GlobalPrincipalization.IsAffineChart A ∧ IsEtaleInclusion P A h := by
  let _ : Algebra P A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower vk.integer P A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType vk.integer A := (Subalgebra.fg_iff_finiteType A).mp hAfg
  have : Algebra.FiniteType P A := Algebra.FiniteType.of_restrictScalars_finiteType vk.integer P A
  have : Algebra.FiniteType vk.integer P := (Subalgebra.fg_iff_finiteType P).mp hPfg
  have : Algebra.FormallyUnramified P A := hU
  have hE : Algebra.Etale P A := hUE P A (Subalgebra.inclusion_injective h) hU
  refine ⟨⟨hAfg, hfrac, fun x hx => ?_⟩, hE⟩
  have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨b, hb⟩ := exists_eq_algebraMap_of_isIntegral_of_etale (P := P) (B := A) (K := K) Subtype.val_injective (fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hb0, rfl⟩) x hx
  rw [hb]
  exact b.2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodChartOfUnramifiedOverMonomial
