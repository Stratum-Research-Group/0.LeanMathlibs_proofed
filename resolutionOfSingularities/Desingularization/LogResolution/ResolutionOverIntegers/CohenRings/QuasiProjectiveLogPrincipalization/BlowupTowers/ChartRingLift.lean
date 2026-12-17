import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ChartLiftExistence
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace CommonApproximation

variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem exists_chartRing_lift_with_coord_values {π : IdealSheaf k K'} {U : PointSpace k K'} (c : ZariskiChart p π U) (X : UntiltPoint V k K' t)
    (hA : ∀ a ∈ c.A, a ∈ X.R ∧ X.seminorm a ≤ 1)
    (hlt : X.seminorm ((∏ i, c.xA i ^ c.C.α i : c.A) : K') < 1) (y : Fin c.n → WittVector p O)
    (hy : ∀ l, ∃ h : ((c.xA l : c.A) : K') ∈ X.R, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltFieldNorm.toUntiltField V X.ξ (y l) = X.η ⟨_, h⟩) :
    ∃ j : c.S →+* WittVector p O, (∀ l, j (c.C.coord l) = y l) ∧
      ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a → ∃ h : ((a : c.A) : K') ∈ X.R,
        algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) (Ideal.Quotient.mk _ (j s)) = X.η ⟨_, h⟩ := by
  obtain ⟨j, hjt, -, hread⟩ := ChartLiftAtCenter.exists_lift_coord_eq_definingEquation_mem_span c (AlgHom.id k K') X hA hlt y hy
  exact ⟨j, hjt, hread⟩

end CommonApproximation
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
