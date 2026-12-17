import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialFactorAtCenter
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.OrderConditionFinite
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PositiveOrthantParameters end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PositiveOrthantParameters

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

namespace UnitBallMembership
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PositiveOrthantParameters

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallMembership.inBall_one_of_inBall_of_le_one {π : IdealSheaf Λ K} {U : PointSpace Λ K} {P Q : UntiltPoint Vp Λ K t} {r : ℝ} (hr : r ≤ 1)
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q r.toNNReal true) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := π) (U := U) (AlgHom.id Λ K) P Q (1 : ℝ).toNNReal true := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := h
  refine ⟨c, j, j', τ, τ', h1, h2, h3, ?_⟩
  simp only [if_true] at h4 ⊢
  exact lt_of_lt_of_le h4 (Real.toNNReal_le_toNNReal hr)

end
end UnitBallMembership

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallMembership Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.PositiveOrthantParameters Pointwise in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.orderAtOfTowerSupBounds_of_existsMonomialFactor (Λ : Type u) [CommRing Λ] [IsDomain Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [CharZero Λ] (p : ℕ)
    [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ)
    (φ : Λ →+* Λ) (hDiv : ExistsMonomialFactorWithNormAtCenter Λ p κ red s t φ) (hLin : NotMemCoordinateIdealAddSqOfGrowthOne Λ p κ red s t φ) : OrderAtOfTowerSupBounds Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC V I J D T If r₀ M L hT hL P hP hPr hG hs hsT hpi x hx hcx
  obtain ⟨m, f', hm, hf'x, hgen, hQ⟩ :=
    hDiv K j F O Vp hOP hAC V I J D T If r₀ M L hT hL P hP hPr hG hs hsT hpi x hx hcx
  have hPf : P.seminorm f' = 0 := by
    have h1 := hQ P (Or.inl rfl)
    rw [hG.1] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hs.ne'
    · exact h
  have hgrow : ∀ r : ℝ, 0 < r → r ≤ 1 → r ≤ sSup {y | ∃ Q : UntiltPoint Vp Λ K t,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧ y = Q.seminorm f'} := by
    intro r hr0 hr1
    have h2 := hG.2 r hr0 hr1
    have hset : {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧
        y = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q} = supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true •
        {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧
          y = Q.seminorm f'} := by
      ext y
      rw [Set.mem_smul_set]
      constructor
      · rintro ⟨Q, hQb, rfl⟩
        exact ⟨Q.seminorm f', ⟨Q, hQb, rfl⟩, by rw [hQ Q (Or.inr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallMembership.inBall_one_of_inBall_of_le_one hr1 hQb)), smul_eq_mul]⟩
      · rintro ⟨_, ⟨Q, hQb, rfl⟩, rfl⟩
        exact ⟨Q, hQb, by rw [hQ Q (Or.inr (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.UnitBallMembership.inBall_one_of_inBall_of_le_one hr1 hQb)), smul_eq_mul]⟩
    have h3 : supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true * r ≤ supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true *
        sSup {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧
          y = Q.seminorm f'} := by
      have h4 : supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P r true = supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P 1 true *
          sSup {y | ∃ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧
            y = Q.seminorm f'} := by
        have h5 : supIdealNormOnBall F (V L) (V 0) (pullback F.X If) P r true = sSup {y | ∃ Q : UntiltPoint Vp Λ K t,
            Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InBall (p := p) (π := frameBoundaryIdeal F) (U := V L) (AlgHom.id Λ K) P Q r.toNNReal true ∧
              y = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q} := rfl
        rw [h5, hset, Real.sSup_smul_of_nonneg hs.le, smul_eq_mul]
      rw [← h4]
      exact h2
    exact le_of_mul_le_mul_left h3 hs
  have hNU : f' ∈ nonUnitsIn x := ⟨hf'x, ((hcx.2 f' hf'x).2).mp (by rw [hPf]; norm_num)⟩
  have hstep := hT.2.2.2.2 (L - 1) (by omega)
  have hL1 : L - 1 + 1 = L := by omega
  rw [hL1] at hstep
  obtain ⟨C, hC⟩ := (hstep.2.2.2.1 x hx).1
  have hlin := hLin K j F O Vp hOP hAC V I J D T If r₀ M L hT hL P hP x hx hcx f' hf'x hPf hgrow C hC
  obtain ⟨Lc, hLc, hy⟩ := exists_isPositiveOrthant_mem_parameters_of_not_mem_span C hC hNU hlin
  exact ⟨m, f', hm, hf'x, hgen, ⟨Lc, hLc, hy⟩, hPf⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
