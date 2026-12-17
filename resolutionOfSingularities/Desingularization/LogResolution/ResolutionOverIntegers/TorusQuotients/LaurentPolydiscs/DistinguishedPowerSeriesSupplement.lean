import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeriesSupplement
open scoped BigOperators
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_ringHom_map_reduceCoeffs_eq_mk (ξ : WittVector p O)
    (ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O) :
    ∃ Ψ : MvPowerSeries (Fin n) (WittVector p O ⧸ Ideal.span {ξ}) →+*
        (WittVector p O ⧸ Ideal.span {ξ}),
      ∀ g, Ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs ξ g) = Ideal.Quotient.mk _ (ψ g) := by
  have hk : ∀ g ∈ RingHom.ker (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs (n := n) ξ),
      (Ideal.Quotient.mk (Ideal.span {ξ})).comp ψ.toRingHom g = 0 := by
    intro g hg
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.ker_reduceCoeffs] at hg
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 hg
    rw [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.algebraMap_eq_C,
      AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self ξ), mul_zero]
  let L := RingHom.liftOfSurjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs (n := n) ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.reduceCoeffs_surjective ξ) ⟨_, hk⟩
  exact ⟨L, fun g => RingHom.liftOfRightInverse_comp_apply _ _ _ _ g⟩
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeriesSupplement
