import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.BranchCountRegularity
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreInParameterSpan
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.ChartAlgebra.HomogeneousComponents
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.DivisorBranchCount
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodAtPrime
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeInCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GoodPrimeOffCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.HomogeneousElements
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialChartParameterIndices
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.MonomialCharts
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ChartParameterExtension
import Desingularization.FunctorialResolution.SncCharts.Ingredients.ParameterAndBranchProperties
namespace Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCountDecrease
open IsLocalRing

universe u

section

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regular_and_goodParameters_of_isGoodAtPrime (C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) [IsNoetherianRing C] (π : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (hπ : π ∈ C) {t : ℕ}
    (e : Fin t → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (Q : Ideal C) [Q.IsPrime] (b : ℕ) (h : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime C π e Q b) :
    (IsRegularLocalRing (Localization.AtPrime Q) ∧
      ∃ (d : ℕ) (y : Fin d → C) (S : Finset (Fin d)), (∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt Q y ∧
        (∀ hπ : π ∈ C, Ideal.span {algebraMap C (Localization.AtPrime Q) ⟨π, hπ⟩} =
          Ideal.span {algebraMap C (Localization.AtPrime Q) (∏ j ∈ S, y j)}) ∧
        ∃ σ : {i : Fin t // ∀ h : e i ∈ C, (⟨e i, h⟩ : C) ∈ Q} → Fin d, Function.Injective σ ∧
          (∀ i, (y (σ i) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = e i.1) ∧ ∀ i, σ i ∉ S) ∧ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount C π Q ≤ b := by
  haveI : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance
  refine h.elim fun d hd => hd.elim fun y hy => hy.elim fun S hS => ?_
  refine ⟨⟨_root_.Desingularization.FunctorialResolution.SncCharts.BranchCountRegularity.isRegularLocalRing_of_span_eq_maximalIdeal _ hS.2.1.1 hS.2.1.2, d, y, S, hS.1, hS.2.1, hS.2.2.2.1,
    hS.2.2.2.2⟩, ?_⟩
  rw [_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.divisorBranchCount_eq_card C π hπ Q y S hS.2.1 (hS.2.2.2.1 hπ)]
  exact hS.2.2.1

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowup_lowersBranchCount_of_parameters (hcc : _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.BlowupChartParametersExtendToRegularSystem.{u}) : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupLowersBranchCount.{u} := by
  intro k _ K _ _ r R _ π t e s hs hgood hb c n hc hg hgZ
  haveI hN : IsNoetherianRing R := hgood.2.1
  have hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R := hgood.1
  have hπR : π ∈ R := hgood.2.2.1
  have hZ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneousIdeal_gradedCentre R π s
  have hft : Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.finiteType_monomialChart R _ c n
  haveI hNC : IsNoetherianRing (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) := Algebra.FiniteType.isNoetherianRing k _
  have hC : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGradedSubalgebra_monomialChart R hR _ hZ c n
  have hπC : π * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ s ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n :=
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mul_monomialInverse_pow_mem_monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n (N := s) (x := ⟨π, hπR⟩) (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.mem_gradedCentre_pow R π e s hgood hb hπR)
  have hπe : π * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ s * (AddMonoidAlgebra.single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ s = π := by
    rw [mul_assoc, ← mul_pow, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n), _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.single_mul_monomialInverse hc, one_pow, mul_one]
  have hloc : ∀ (Q : Ideal (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n)) [Q.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal _ Q →
      _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.IsGoodAtPrime (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) (π * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ s) (Fin.snoc e (AddMonoidAlgebra.single n c)) Q
        (s - 1) := by
    intro Q _ hQ
    by_cases hgQ : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChartInclusion R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n ⟨_, hg⟩ ∈ Q
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_monomialChart_of_mem hcc R π e s hgood hb n hc hg hgZ Q hQ hgQ _ hπC hπe hC
    · exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isGoodAtPrime_monomialChart_of_notMem R π e s hgood (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) (fun P _ hP h => _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre_le_of_le_divisorBranchCount R π s P hP h) n hc hg hgZ Q hQ hgQ
        _ hπe hC
  have hpow : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ s : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) := by
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse, AddMonoidAlgebra.single_pow]; exact _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_single _ _
  refine ⟨hft, π * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ s, hπC, hπe, ⟨hC, hNC, hπC,
    _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_mul hgood.2.2.2.1 hpow, fun i => ?_, fun Q hQp hQ => ?_⟩, fun Q hQp hQ => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]; exact ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R _ c n hg, _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.isHomogeneous_single c n⟩
    · rw [Fin.snoc_castSucc]; exact ⟨_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.le_monomialChart R _ c n (hgood.2.2.2.2.1 i).1, (hgood.2.2.2.2.1 i).2⟩
  · exact (@_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regular_and_goodParameters_of_isGoodAtPrime k _ K _ _ r (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) hNC _ hπC _ _ Q hQp _ (@hloc Q hQp hQ)).1
  · exact (@_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.regular_and_goodParameters_of_isGoodAtPrime k _ K _ _ r (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.monomialChart R (_root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R π s) c n) hNC _ hπC _ _ Q hQp _ (@hloc Q hQp hQ)).2

theorem _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowup_lowersBranchCount : _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.CentreBlowupLowersBranchCount.{u} := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowup_lowersBranchCount_of_parameters _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.blowupChartParameters_extend

end

end Desingularization.FunctorialResolution.SncCharts.GradedCentres.BranchCountDecrease
