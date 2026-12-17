import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.MovesFormBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.mapQuotientMk (ξ : WittVector p O) :
    MvPowerSeries (Fin n) (WittVector p O) →+*
      MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
  MvPowerSeries.map (Ideal.Quotient.mk _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.mapQuotientMk_surjective (ξ : WittVector p O) : Function.Surjective (mapQuotientMk (n := n) ξ) := by
  intro g
  refine ⟨(show MvPowerSeries (Fin n) (WittVector p O) from
    fun m => Function.surjInv Ideal.Quotient.mk_surjective (MvPowerSeries.coeff m g)), ?_⟩
  refine MvPowerSeries.ext fun m => ?_
  rw [mapQuotientMk, MvPowerSeries.coeff_map]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective (MvPowerSeries.coeff m g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.algebraMap_eq_C (x : WittVector p O) :
    algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x = MvPowerSeries.C x := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.ker_mapQuotientMk (ξ : WittVector p O) :
    RingHom.ker (mapQuotientMk (n := n) ξ) = Ideal.span {MvPowerSeries.C ξ} := by
  apply le_antisymm
  · intro φ hφ
    rw [RingHom.mem_ker] at hφ
    have hc : ∀ m, MvPowerSeries.coeff m φ ∈ Ideal.span {ξ} := fun m => by
      have := congrArg (MvPowerSeries.coeff m) hφ
      rw [mapQuotientMk, MvPowerSeries.coeff_map, map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    choose t ht using fun m => Ideal.mem_span_singleton'.1 (hc m)
    refine Ideal.mem_span_singleton'.2
      ⟨(show MvPowerSeries (Fin n) (WittVector p O) from fun m => t m), ?_⟩
    refine MvPowerSeries.ext fun m => ?_
    rw [MvPowerSeries.coeff_mul_C]
    exact ht m
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    refine MvPowerSeries.ext fun m => ?_
    rw [mapQuotientMk, MvPowerSeries.coeff_map, MvPowerSeries.coeff_C, map_zero]
    split_ifs
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ)
    · exact map_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.distinguishedPowerSeries_eq_algebraMap_mul {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    distinguishedPowerSeries (p := p) (n := n) a₀ (algebraMap (WittVector p O) _ (-(↑u⁻¹ : WittVector p O))) =
      algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O))
        ((↑u⁻¹ : WittVector p O) * ξ) := by
  have e : (p : WittVector p O) - WittVector.teichmuller p a₀ * (-(↑u⁻¹ : WittVector p O)) =
      (↑u⁻¹ : WittVector p O) * ξ := by
    have : (↑u⁻¹ : WittVector p O) * u = 1 := u.inv_mul
    rw [hξ]
    linear_combination (-(p : WittVector p O)) * this
  unfold distinguishedPowerSeries
  rw [← map_mul, ← map_sub, e]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.span_distinguishedPowerSeries_eq_ker_mapQuotientMk {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    Ideal.span {(distinguishedPowerSeries (p := p) (n := n) a₀
      (algebraMap (WittVector p O) _ (-(↑u⁻¹ : WittVector p O))))} =
      RingHom.ker (mapQuotientMk (n := n) ξ) := by
  rw [ker_mapQuotientMk, distinguishedPowerSeries_eq_algebraMap_mul hξ, map_mul, algebraMap_eq_C]
  exact Ideal.span_singleton_mul_left_unit
    ((Units.map (MvPowerSeries.C (σ := Fin n)).toMonoidHom u⁻¹).isUnit) _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.quotientDistinguishedEquiv {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {(distinguishedPowerSeries (p := p) (n := n) a₀
      (algebraMap (WittVector p O) _ (-(↑u⁻¹ : WittVector p O))))}) ≃+*
      MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
  (Ideal.quotEquivOfEq (span_distinguishedPowerSeries_eq_ker_mapQuotientMk hξ)).trans (RingHom.quotientKerEquivOfSurjective (mapQuotientMk_surjective ξ))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.quotientDistinguishedEquiv_mk {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    quotientDistinguishedEquiv hξ (Ideal.Quotient.mk _ g) = mapQuotientMk ξ g := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient.exists_map_mapQuotientMk_eq (ξ : WittVector p O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    ∃ Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+*
        (WittVector p O ⧸ Ideal.span {ξ}),
      ∀ g, Ψ (mapQuotientMk ξ g) = Ideal.Quotient.mk _ (ψ g) := by
  have hk : ∀ g ∈ RingHom.ker (mapQuotientMk (n := n) ξ),
      (Ideal.Quotient.mk (Ideal.span {ξ})).comp ψ.toRingHom g = 0 := by
    intro g hg
    rw [ker_mapQuotientMk] at hg
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hg
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← algebraMap_eq_C,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), mul_zero]
  let L := RingHom.liftOfSurjective (mapQuotientMk (n := n) ξ) (mapQuotientMk_surjective ξ) ⟨_, hk⟩
  exact ⟨L, fun g => RingHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
