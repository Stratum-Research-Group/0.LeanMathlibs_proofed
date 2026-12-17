import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ValuedPointOfDvrLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPoint
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLifts
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.NaturalLiftsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Mathlib
namespace Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPointSupplement
section

universe u w w'

section

variable {C : Type*} [CommRing C] [IsDomain C]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.identityPrinciple_of_dvrPoint {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsValuedPointOfDvrLocalization.{u, w} V) : _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.IdentityPrinciple.{u, w, w'} V := by
  intro hS C _ _ _ _ ι _ x α hx hf0 A' _ g₁ g₂ h
  have : IsNoetherianRing C := Algebra.EssFiniteType.isNoetherianRing (ZMod p) C
  ext a
  obtain ⟨d₁, hd₁⟩ := Ideal.Quotient.mk_surjective (g₁ a)
  obtain ⟨d₂, hd₂⟩ := Ideal.Quotient.mk_surjective (g₂ a)
  rw [← hd₁, ← hd₂, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.prod_pow_dvd_of_emultiplicity_le x α hx Finset.univ _ fun i _ hpi hαi => ?_
  have : (Ideal.span {x i}).IsPrime := (Ideal.span_singleton_prime hpi.ne_zero).mpr hpi
  have hfq : (∏ j, x j ^ α j) ∈ Ideal.span {x i} := Ideal.mem_span_singleton.mpr
    (dvd_trans (dvd_pow_self _ hαi.ne') (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
  obtain ⟨φ, hφ0, hφ1, hiff⟩ := hD hS C (Ideal.span {x i}) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.isDiscreteValuationRing_localization_span_prime hpi) _ hfq
    (mem_nonZeroDivisors_of_ne_zero hf0)
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.PrimeMultiplicity.emultiplicity_le_of_mem_span_localization hpi
  rw [hiff, map_sub]
  exact h φ hφ0 hφ1 a d₁ d₂ hd₁ hd₂

end

end Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.IdentityPrincipleOfDvrPointSupplement
