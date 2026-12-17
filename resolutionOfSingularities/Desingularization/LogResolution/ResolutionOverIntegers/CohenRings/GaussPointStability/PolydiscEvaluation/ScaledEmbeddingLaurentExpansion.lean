import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.MovesFormBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.UntiltBallProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowTruncation
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UnitLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.hasSubst_scaledEmbedding (n₀ l : ℕ) (ρ : O) :
    MvPowerSeries.HasSubst (fun i : Fin n₀ => (algebraMap (WittVector p O) (MvPowerSeries (Fin (n₀ + l))
      (WittVector p O)) (WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i))) :=
  ⟨fun s => by simp, fun d => Set.toFinite _⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.scaledEmbedding (n₀ l : ℕ) (ρ : O) :
    MvPowerSeries (Fin n₀) (WittVector p O) →ₐ[WittVector p O] MvPowerSeries (Fin (n₀ + l)) (WittVector p O) :=
  MvPowerSeries.substAlgHom (hasSubst_scaledEmbedding n₀ l ρ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.scaledEmbedding_X (n₀ l : ℕ) (ρ : O) (i : Fin n₀) :
    scaledEmbedding n₀ l ρ (MvPowerSeries.X i) = algebraMap (WittVector p O) (MvPowerSeries (Fin (n₀ + l))
      (WittVector p O)) (WittVector.teichmuller p ρ) * MvPowerSeries.X (Fin.castAdd l i) :=
  MvPowerSeries.substAlgHom_X _ i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.scaledEmbedding_distinguishedPowerSeries (n₀ l : ℕ) (ρ π₀ : O) (h : MvPowerSeries (Fin n₀) (WittVector p O)) :
    scaledEmbedding n₀ l ρ (distinguishedPowerSeries π₀ h) = distinguishedPowerSeries π₀ (scaledEmbedding n₀ l ρ h) := by
  unfold distinguishedPowerSeries
  rw [map_sub, map_mul, AlgHom.commutes, AlgHom.commutes]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.oneAddVarXUnit (n₀ l : ℕ) (j : Fin l) : (MvPowerSeries (Fin (n₀ + l)) (WittVector p O))ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.2 (by simp) :
    IsUnit (1 + MvPowerSeries.X (Fin.natAdd n₀ j) : MvPowerSeries (Fin (n₀ + l)) (WittVector p O))).unit

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.coe_oneAddVarXUnit (n₀ l : ℕ) (j : Fin l) : ((oneAddVarXUnit (p := p) (O := O) n₀ l j : MvPowerSeries (Fin (n₀ + l))
    (WittVector p O))) = 1 + MvPowerSeries.X (Fin.natAdd n₀ j) := rfl

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.laurentExpansion (n₀ l : ℕ) (ρ : O) (F : LaurentPowerSeries p O n₀ l) : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) :=
  F.sum fun J g => scaledEmbedding n₀ l ρ g * ((∏ j, (oneAddVarXUnit n₀ l j) ^ (J j) : (MvPowerSeries (Fin (n₀ + l)) (WittVector p O))ˣ) :
    MvPowerSeries (Fin (n₀ + l)) (WittVector p O))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.map_coe_prod_zpow_eq_of_map_eq {ι M M' R : Type*} [Fintype ι] [CommMonoid M] [CommMonoid M'] [CommMonoid R]
    (f : M →* R) (g : M' →* R) (a : ι → Mˣ) (b : ι → M'ˣ) (hab : ∀ i, f (a i) = g (b i)) (J : ι → ℤ) :
    f ((∏ i, a i ^ J i : Mˣ) : M) = g ((∏ i, b i ^ J i : M'ˣ) : M') := by
  rw [← Units.coe_map f, ← Units.coe_map g, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, map_zpow]
  congr 1
  exact Units.ext (by simpa using hab i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding.mk_evalLaurent_eq_mk_laurentExpansion (n₀ l : ℕ) (ρ : O) (ψ' : MvPowerSeries (Fin (n₀ + l)) (WittVector p O) →ₐ[WittVector p O]
    WittVector p O) (q : PolydiscPoint p O n₀ l) (hq : ∀ g, ψ' (scaledEmbedding n₀ l ρ g) = q.2.1 g) (I : Ideal (WittVector p O))
    (hγ : ∀ j, Ideal.Quotient.mk I (WittVector.teichmuller p (q.2.2 j : O)) =
      Ideal.Quotient.mk I (ψ' (1 + MvPowerSeries.X (Fin.natAdd n₀ j))))
    (F : LaurentPowerSeries p O n₀ l) : Ideal.Quotient.mk I (evalLaurent F q) = Ideal.Quotient.mk I (ψ' (laurentExpansion n₀ l ρ F)) := by
  unfold evalLaurent laurentExpansion
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun J _ => ?_
  dsimp only
  rw [map_mul, map_mul, map_mul, hq]
  congr 1
  have := map_coe_prod_zpow_eq_of_map_eq (Ideal.Quotient.mk I).toMonoidHom ((Ideal.Quotient.mk I).toMonoidHom.comp
    ψ'.toRingHom.toMonoidHom) (fun i => Units.map (WittVector.teichmuller p) (q.2.2 i)) (oneAddVarXUnit n₀ l)
    (fun i => by simpa [coe_oneAddVarXUnit] using hγ i) J
  simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.ScaledEmbedding
