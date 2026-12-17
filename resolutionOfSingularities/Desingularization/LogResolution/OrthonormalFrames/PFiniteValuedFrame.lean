import Desingularization.LogResolution.UniformizationStates.ValuedPBasisFrames
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ThickFinitePBasis
open scoped NNReal

universe u
namespace Desingularization.LogResolution.FrameConstructions.PFiniteValuedField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ}

theorem isPBasis_of_isPBasis [Fact p.Prime] [CharP K p] {n : ℕ} {τ : Fin n → K} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p τ) :
    IsPBasis τ := by
  unfold IsPBasis
  rw [Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.ringExpChar_eq_of_charP_prime p K]
  exact h

theorem charP_of_charP [CharP k p] : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p

variable {v : Valuation K ℝ≥0} {G : GroundField p K v} {n : ℕ} {t : Fin n → K} {s e' : ℕ}

theorem isSeparatingBasis [Fact p.Prime] [CharP k p] (hF : ValuedPBasisFrame k p v G t s e') : IsSeparatingBasis k t := by
  haveI : CharP K p := charP_of_charP (k := k)
  exact isPBasis_of_isPBasis hF.sep

theorem hasFinitePBasis [Fact p.Prime] [CharP k p] (hF : ValuedPBasisFrame k p v G t s e') : HasFinitePBasis K := ⟨n, t, isSeparatingBasis hF⟩

theorem valuation_algebraMap_eq_one_of_isLargeValuedField {P : Type u} [NormedField P] [Algebra k P] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ι : K →ₐ[k] P)
    (hι : ∀ g, ‖ι g‖ = v g) : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1 := by
  intro c hc
  apply NNReal.coe_injective
  rw [← hι, ι.commutes]
  exact hB.triv c hc

theorem isPFiniteValued [Fact p.Prime] [CharP k p] (hF : ValuedPBasisFrame k p v G t s e')
    (htr : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) : IsPFiniteValued k v :=
  ⟨htr, hasFinitePBasis hF, hF.vff⟩

theorem isPFiniteValued_of_isLargeValuedField [Fact p.Prime] [CharP k p] (hF : ValuedPBasisFrame k p v G t s e') {P : Type u} [NormedField P]
    [Algebra k P] (hB : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (ι : K →ₐ[k] P) (hι : ∀ g, ‖ι g‖ = v g) : IsPFiniteValued k v :=
  isPFiniteValued hF (valuation_algebraMap_eq_one_of_isLargeValuedField hB ι hι)

theorem hasBoundedDerivations [Fact p.Prime] [CharP k p] (hF : ValuedPBasisFrame k p v G t s e') : HasBoundedDerivations k v := by
  haveI : CharP K p := charP_of_charP (k := k)
  exact Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.ExpCharPBasis.thick_of_finitePBasis k K p v (hasFinitePBasis hF) hF.thick

end Desingularization.LogResolution.FrameConstructions.PFiniteValuedField
