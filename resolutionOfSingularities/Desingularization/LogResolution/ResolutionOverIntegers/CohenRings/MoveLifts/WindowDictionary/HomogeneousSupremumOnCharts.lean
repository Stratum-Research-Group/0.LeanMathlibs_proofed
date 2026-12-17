import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.WindowPremises
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

namespace BallSupremumNorm
variable (Λ : Type u) [CommRing Λ]

theorem untiltPoint_seminorm_nonneg {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} (P : UntiltPoint Vp Λ K t) (f : K) :
    0 ≤ P.seminorm f := by
  unfold UntiltPoint.seminorm
  split_ifs <;> simp

theorem ballSupNorm_nonneg {K : Type u} [Field K] [Algebra Λ K] {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)
    (V : PointSpace Λ K) (T I : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) : 0 ≤ ballSupNorm F V T I P := by
  apply Real.sSup_nonneg
  rintro r ⟨Q, -, rfl⟩
  apply Real.sSup_nonneg
  rintro r ⟨R, -, -, f, -, rfl⟩
  exact untiltPoint_seminorm_nonneg Λ Q f

end BallSupremumNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
