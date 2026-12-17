import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormRestricted
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
section

universe u

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n l : ℕ) : Type u :=
  (Fin l →₀ ℤ) →₀ MvPowerSeries (Fin n) (WittVector p O)

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n l : ℕ) : Type u :=
  (Fin n → O) × (MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) × (Fin l → Oˣ)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
