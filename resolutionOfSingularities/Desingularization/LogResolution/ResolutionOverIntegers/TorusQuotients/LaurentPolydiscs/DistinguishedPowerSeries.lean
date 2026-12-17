import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ}

noncomputable def reduceCoeffs (ξ : WittVector p O) :
    MvPowerSeries (Fin n) (WittVector p O) →+*
      MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
  MvPowerSeries.map (Ideal.Quotient.mk _)

theorem reduceCoeffs_surjective (ξ : WittVector p O) : Function.Surjective (reduceCoeffs (n := n) ξ) := by
  intro g
  refine ⟨(show MvPowerSeries (Fin n) (WittVector p O) from
    fun m => Function.surjInv Ideal.Quotient.mk_surjective (MvPowerSeries.coeff m g)), ?_⟩
  refine MvPowerSeries.ext fun m => ?_
  rw [reduceCoeffs, MvPowerSeries.coeff_map]
  exact Function.surjInv_eq Ideal.Quotient.mk_surjective (MvPowerSeries.coeff m g)

theorem algebraMap_eq_C (x : WittVector p O) :
    algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) x = MvPowerSeries.C x := rfl

theorem ker_reduceCoeffs (ξ : WittVector p O) :
    RingHom.ker (reduceCoeffs (n := n) ξ) = Ideal.span {MvPowerSeries.C ξ} := by
  apply le_antisymm
  · intro φ hφ
    rw [RingHom.mem_ker] at hφ
    have hc : ∀ m, MvPowerSeries.coeff m φ ∈ Ideal.span {ξ} := fun m => by
      have := congrArg (MvPowerSeries.coeff m) hφ
      rw [reduceCoeffs, MvPowerSeries.coeff_map, map_zero] at this
      exact Ideal.Quotient.eq_zero_iff_mem.1 this
    choose t ht using fun m => Ideal.mem_span_singleton'.1 (hc m)
    refine Ideal.mem_span_singleton'.2
      ⟨(show MvPowerSeries (Fin n) (WittVector p O) from fun m => t m), ?_⟩
    refine MvPowerSeries.ext fun m => ?_
    rw [MvPowerSeries.coeff_mul_C]
    exact ht m
  · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]
    refine MvPowerSeries.ext fun m => ?_
    rw [reduceCoeffs, MvPowerSeries.coeff_map, MvPowerSeries.coeff_C, map_zero]
    split_ifs
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ)
    · exact map_zero _

theorem distinguishedPowerSeries_eq_algebraMap_inv_mul {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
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

theorem span_distinguishedPowerSeries_eq_ker_reduceCoeffs {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    Ideal.span {(distinguishedPowerSeries (p := p) (n := n) a₀
      (algebraMap (WittVector p O) _ (-(↑u⁻¹ : WittVector p O))))} =
      RingHom.ker (reduceCoeffs (n := n) ξ) := by
  rw [ker_reduceCoeffs, distinguishedPowerSeries_eq_algebraMap_inv_mul hξ, map_mul, algebraMap_eq_C]
  exact Ideal.span_singleton_mul_left_unit
    ((Units.map (MvPowerSeries.C (σ := Fin n)).toMonoidHom u⁻¹).isUnit) _

noncomputable def quotientPowerSeriesEquiv {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u) :
    (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {(distinguishedPowerSeries (p := p) (n := n) a₀
      (algebraMap (WittVector p O) _ (-(↑u⁻¹ : WittVector p O))))}) ≃+*
      MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) :=
  (Ideal.quotEquivOfEq (span_distinguishedPowerSeries_eq_ker_reduceCoeffs hξ)).trans (RingHom.quotientKerEquivOfSurjective (reduceCoeffs_surjective ξ))

theorem quotientPowerSeriesEquiv_mk {ξ : WittVector p O} {a₀ : O} {u : (WittVector p O)ˣ}
    (hξ : ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    quotientPowerSeriesEquiv hξ (Ideal.Quotient.mk _ g) = reduceCoeffs ξ g := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
