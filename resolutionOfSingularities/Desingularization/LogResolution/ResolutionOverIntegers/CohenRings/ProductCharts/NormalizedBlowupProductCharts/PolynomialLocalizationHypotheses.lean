import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.RegularParametersAscend
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.PolynomialLocalizationProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection

namespace ProductChartBlowup

open IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas (PolynomialLocalization)

universe u

def RegularParametersAscendToPolynomialLocalization : Prop := ∀ (R : Type u) [CommRing R] [IsRegularLocalRing R] (N : ℕ)
  (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime], P.comap MvPolynomial.C = maximalIdeal R →
  ∀ {s : ℕ} (x : Fin s → R), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x →
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters (fun l => algebraMap R (PolynomialLocalization R N P) (x l))

def SncDescendsFromPolynomialLocalization : Prop := ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (N : ℕ)
  (P : Ideal (MvPolynomial (Fin N) R)) [P.IsPrime], P.comap MvPolynomial.C = maximalIdeal R →
  IsRegularLocalRing (PolynomialLocalization R N P) →
  ∀ (g : R) {s : ℕ} (x : Fin s → PolynomialLocalization R N P), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x →
    (Ideal.span {algebraMap R (PolynomialLocalization R N P) g}).radical = (Ideal.span {∏ l, x l}).radical →
    IsRegularLocalRing R ∧ ∃ (r : ℕ) (t : Fin r → R), Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters t ∧
      (Ideal.span {g}).radical = (Ideal.span {∏ i, t i}).radical

def RegularParametersAscendOfPolynomialLocalization : Prop := RegularParametersAscendToPolynomialLocalization.{u} → ∀ (k : Type u) [Field k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal.PartOfRegularSystemOfParametersAscends k

def SncDescendsFromProductChartOfPolynomialLocalization : Prop := SncDescendsFromPolynomialLocalization.{u} → ∀ (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k], Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.ProductPullbackNormAndSncPrincipal.SncDescendsFromProductChart k

end ProductChartBlowup

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection
