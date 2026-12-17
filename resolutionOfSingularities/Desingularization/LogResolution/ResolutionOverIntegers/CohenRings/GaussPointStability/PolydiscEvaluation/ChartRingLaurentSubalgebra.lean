import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.LaurentSubalgebraCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.FormalExpansionOfMonomials
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation (laurentSubalgebra mem_laurentSubalgebra_of_isIntegral)
universe u

namespace LaurentSubalgebra
section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem untiltNorm_prod_coord_pow_ne_zero (V : PerfectCompleteValuation p O) {n : ℕ} {S : Type u} [CommRing S] (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (j : S →+* WittVector p O)
    (τ : Fin n → O) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V C j τ) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) :
    untiltNorm V ξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := hj
  change untiltNormMonoidHom V hξ (j (∏ i, C.coord i ^ C.α i)) ≠ 0
  simp only [map_prod, map_pow]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ C.xs
  · obtain ⟨w, hw, he⟩ := h1 i hi
    have hτ : τ i ≠ 0 := fun h0 => h2 (Finset.prod_eq_zero (Finset.mem_univ i)
      (by rw [h0]; exact zero_pow (by have := C.α_pos i hi; omega)))
    apply pow_ne_zero
    change untiltNorm V ξ (j (C.coord i)) ≠ 0
    rw [he, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).2.1, (ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1]
    exact mul_ne_zero (fun h => hτ (V.eq_zero _ h)) (untiltNorm_ne_zero_of_isUnit V hξ hw)
  · rw [C.α_zero i hi, pow_zero]
    exact one_ne_zero

variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem boundaryMonomial_ne_zero {V : PerfectCompleteValuation p O} {F₀ : EquivariantBoundaryVariety k K 0} {N l : ℕ} {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K'} {m : ℕ} {t : Fin m → k}
    {P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint V k K' t} (S : PolydiscData V F₀ N X' P) : ((boundaryMonomial S.c : S.c.A) : K) ≠ 0 := by
  intro h0
  obtain ⟨hR, hη⟩ := S.lift.2.2 (boundaryMonomial S.c) S.c.C.monomial (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentExpansion.toQuotient_boundaryMonomial S.c).symm
  apply algebraMap_mk_ne_zero_of_untiltNorm_ne_zero V P.dist (untiltNorm_prod_coord_pow_ne_zero V S.c.C S.j S.τ S.lift.2.1 P.dist)
  change algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (S.j S.c.C.monomial)) = 0
  rw [hη]
  have : (⟨_, hR⟩ : P.R) = 0 :=
    Subtype.ext (by change (IsScalarTower.toAlgHom k K K') _ = 0; rw [h0, map_zero])
  rw [this, map_zero]

end
end LaurentSubalgebra

theorem chartRing_le_laurentSubalgebra (k : Type u) [CommRing k] [IsLocalRing k] : ChartRingLeLaurentSubalgebra k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t₀ φ₀ _ _ _ F₀ N l X' _ P _ S
  have hπ := boundaryMonomial_ne_zero S
  rw [laurentSubalgebra_eq]
  have hB : Algebra.adjoin k (((mapToExtensionField (K' := K') S.c.A : Subalgebra k K') : Set K') ∪ (S.E : Set K')) ≤
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSubalgebraEvaluation.laurentSubalgebra S.c.A (boundaryMonomial S.c) X'.v := by
    apply Algebra.adjoin_le
    rintro y (hy | hy)
    · obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hy
      exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨⟨a, ha⟩, rfl⟩)))
    · exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.LaurentSubalgebra.mem_laurentSubalgebra_of_isLaurentMonomial S.c X'.v hπ y (S.mono y hy)
  unfold PolydiscData.chartRing Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.toricChart ToricExtension.normalization
  apply Algebra.adjoin_le
  intro x hx
  exact mem_laurentSubalgebra_of_isIntegral _ _ _ hπ X'.indep X'.gen S.c.chart.2.2 x
    (IsIntegral.map_of_comp_eq (Subalgebra.inclusion hB).toRingHom (RingHom.id K') rfl hx)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation
