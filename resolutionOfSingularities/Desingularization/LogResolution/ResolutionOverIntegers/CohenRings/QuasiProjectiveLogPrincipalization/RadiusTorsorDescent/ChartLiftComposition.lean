import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.ChartLiftsOfUntilts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPointRestriction

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem isChartLift_comp_logLift {π : IdealSheaf Λ K} {U : PointSpace Λ K} {π' : IdealSheaf Λ K'} {U' : PointSpace Λ K'} (ι : K →ₐ[Λ] K')
    (c : ZariskiChart p π U) (c'' : ZariskiChart p π' U') (L : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.LogLift p c.C c''.C) (hA : ∀ a ∈ c.A, ι a ∈ c''.A)
    (hL : ∀ (a : K) (ha : a ∈ c.A) (ha'' : ι a ∈ c''.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι ⟨a, ha⟩ →
      Ideal.Quotient.mk _ (L.Φ s) = c''.fch.ι ⟨ι a, ha''⟩)
    {P : UntiltPoint V Λ K' t} {j : c''.S →+* WittVector p O} {τ : Fin c''.n → O}
    (h : IsChartLift c'' (AlgHom.id Λ K') P j τ) : ∃ τ', IsChartLift c ι P (j.comp L.Φ) τ' :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.exists_isChartLift_comp_logLift ι c c'' L hA hL h

theorem isChartLift_id_of_untiltRestrictsTo {π : IdealSheaf Λ K} {U : PointSpace Λ K} (ι : K →ₐ[Λ] K') (c : ZariskiChart p π U) {P : UntiltPoint V Λ K' t}
    {P₀ : UntiltPoint V Λ K t} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (h : IsChartLift c ι P j τ)
    (hr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UntiltRestrictsTo ι P P₀) : IsChartLift c (AlgHom.id Λ K) P₀ j τ :=
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.BallShrinking.isChartLift_of_untiltRestrictsTo ι c h hr

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.GaussPointRestriction
