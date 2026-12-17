import LargeCharacteristic.Mixed.LogDescent.Defs
import LargeCharacteristic.Mixed.LogGerm.Special
import LargeCharacteristic.Mixed.LogDescent.FormalFibreSep
import LargeCharacteristic.Mixed.LogDescent.LiftProof
import LargeCharacteristic.Mixed.LogDescent.Delta

noncomputable section

universe u

open scoped ENNReal Classical

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {d p₀ : ℕ} (gau : Gauge (d + 2)) (hg : ∀ p, p₀ ≤ p → gau.Good p)

include hg in

theorem logLift_of_isLogLift {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] (e : ι → O) (hO : LogLocal p₀ d O e) (hmu : 1 < logOMu O e)
    (hw0 : logOWeights gau O e ≠ 0) {m a f : ℕ} (x : Fin m → O) (Y : Fin a → O) (u : Fin f → O)
    (w : Fin a → ℚ)
    (hL : IsLogLift (logOIdeal gau O e) (logOCentre gau O e) e (logOWeights gau O e) x Y u w) :
    IsLogGermLift (e := logOFamily O e) gau (fun i => algebraMap O (logCompletion O) (x i))
        (fun j => algebraMap O (logCompletion O) (Y j))
        (fun k => algebraMap O (logCompletion O) (u k)) w ∧
      (fun k => (logEpStar (logCompletion O) (logOFamily O e) gau gau k : ℝ)) ∈
        logOmega (e := logOFamily O e) (fun i => algebraMap O (logCompletion O) (x i))
          (fun j => algebraMap O (logCompletion O) (Y j)) w :=
  logLiftProof_main gau hg e hO x Y u w hL

theorem logFormalFibre_sep {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    [IsDomain O] (hO : IsExcellentRing O) (hp : (ringChar (ResidueField O)).Prime)
    (y₁ : Ideal O) [y₁.IsPrime] (hpy : ((ringChar (ResidueField O) : ℕ) : O) ∈ y₁)
    (y' : Ideal (logCompletion O)) [y'.IsPrime]
    (hy' : y' ∈ (y₁.map (algebraMap O (logCompletion O))).minimalPrimes)
    (hcomap : y₁ = y'.comap (algebraMap O (logCompletion O))) :
    (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hcomap).Flat ∧
      (maximalIdeal (Localization.AtPrime y₁)).map
          (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O)) hcomap) =
        maximalIdeal (Localization.AtPrime y') ∧
      IsPSeparable (ringChar (ResidueField O))
        (ResidueField.map (Localization.localRingHom y₁ y' (algebraMap O (logCompletion O))
          hcomap)) :=
  logFormalFibreSep_main hO hp y₁ hpy y' hy' hcomap

include hg in

theorem logO_map_ideals {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]
    {ι : Type} [Fintype ι] (e : ι → O) (hO : LogLocal p₀ d O e) (hmu : 1 < logOMu O e)
    (hw0 : logOWeights gau O e ≠ 0) :
    (∀ r : ℝ, 0 < r → r ≤ 1 → (logOIdeal gau O e r).map (algebraMap O (logCompletion O)) =
      logDIdeal (logCompletion O) (logOFamily O e) gau gau r) ∧
    (logOCentre gau O e).map (algebraMap O (logCompletion O)) =
      logPStar (logCompletion O) (logOFamily O e) gau gau :=
  ⟨(logDelta_at gau hg hO hmu hw0).map_ideal, (logDelta_at gau hg hO hmu hw0).map_centre⟩

end LargeCharacteristic.Mixed

end
