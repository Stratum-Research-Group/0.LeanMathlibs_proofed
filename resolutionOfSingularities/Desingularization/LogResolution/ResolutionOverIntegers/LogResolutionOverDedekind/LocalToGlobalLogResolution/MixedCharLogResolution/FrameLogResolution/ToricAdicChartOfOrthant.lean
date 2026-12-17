import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ProdNatOrthantToric
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ChartOfProdNatOrthant
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem nonempty_toricAdicChart_of_isProdNatOrthant (p : ℕ) [Fact p.Prime] (A : Subalgebra k K) {r₁ b : ℕ} {Q : AddSubmonoid (Fin (r₁ + b) → ℤ)}
    {Q₁ : AddSubmonoid (Fin r₁ → ℤ)} (e : Fin (r₁ + b) → Kˣ) (α₁ β₁ : Fin r₁ → ℤ) (hQ : IsProdNatOrthant Q Q₁)
    (T : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q e (Fin.append α₁ 0) (Fin.append β₁ 1)) :
    Nonempty (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.ToricAdicChart p A Q₁ (fun i => e (Fin.castAdd b i)) α₁ β₁) :=
  Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.VariableSplitting.chartOfProdNatOrthant p A Q Q₁ e α₁ β₁ hQ T

end
end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitToricChart
