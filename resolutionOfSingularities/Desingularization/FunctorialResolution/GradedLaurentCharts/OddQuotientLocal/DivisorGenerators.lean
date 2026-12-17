import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.ContractedSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.GeneratorExistence
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.HomogeneousColon
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.IdealOfSet
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator.OddIdealLocalGenerator
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.PiElement
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.RegularQuotient
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorGenerators
universe u

section

open AddMonoidAlgebra

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {r : ℕ}
variable {D : Fin r} {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator {Dset : Finset (Fin r)} {cπ : K} {nπ : Fin r → ℤ} {τ : Fin r → K} (hD : D ∈ Dset)
    (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hN : IsNoetherianRing R] (ht : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotient.WeightTwoUnit D R (τ D) (2 • Pi.single D 1))
    (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R) (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset) {P : Ideal R} [hPp : P.IsPrime]
    (hloc : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P → ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) z}) :
    ∃ (z s : R) (n q : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.OddIdealLocalGenerator D R P z s n q ∧ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P → z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) z}) := by
  by_cases hoddP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P
  · obtain ⟨z, hz, hlz⟩ := hloc hoddP
    obtain ⟨s, n, q, hop⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator_of_le hR hoddP hz hlz
    exact ⟨z, s, n, q, hop, fun _ => ⟨hz, hlz⟩⟩
  · obtain ⟨z, s, n, q, hop, -⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_oddIdealLocalGenerator_of_not_le ht hoddP
    exact ⟨z, s, n, q, hop, fun h => absurd ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.oddIdeal_le_divisorIdeal hD hu hroot).trans h) hoddP⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_parameter_generating_divisorIdeal {Dset : Finset (Fin r)} {s : ℕ} {zG : Fin s → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {cπ : K}
    {nπ : Fin r → ℤ} {dG : Fin r → Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hD : D ∈ Dset) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R) [hN : IsNoetherianRing R]
    (hc : cπ ≠ 0) (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (hu : ∀ D' ∈ Dset, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.coordinate D' ∈ R)
    (hroot : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization R cπ nπ Dset)
    (hπcl : ∀ (P : Ideal R) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P →
      ((∀ h : single nπ cπ ∈ R, (⟨_, h⟩ : R) ∈ P) ↔ ∃ i, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P))
    (hncc : ∀ D ∈ Dset, ∀ D₀ ∉ Dset, ∀ P ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).minimalPrimes, ¬ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D₀) ≤ P)
    {P : Ideal R} [hPp : P.IsPrime] (hP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal R P) [IsRegularLocalRing (Localization.AtPrime P)]
    (hIle : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ ≤ P) {z : R} (hz : z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R)
    (hlz : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) z})
    {d : ℕ} {y : Fin d → R} (hy : ∀ j, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneous (y j : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (hrsp : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsRegularParametersAt P y)
    (σ : {i : Fin s // _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i) ≤ P} ⊕ {D : Fin r // D ∉ Dset ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D) ≤ P} → Fin d)
    (hσz : ∀ i, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (zG i.1)).map (algebraMap R (Localization.AtPrime P)) =
          Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inl i)))})
    (hσd : ∀ D, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.idealOfSet R (dG D.1)).map (algebraMap R (Localization.AtPrime P)) =
          Ideal.span {algebraMap R (Localization.AtPrime P) (y (σ (Sum.inr D)))}) :
    ∃ j, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ).map (algebraMap R (Localization.AtPrime P)) =
        Ideal.span {algebraMap R (Localization.AtPrime P) (y j)} ∧ ∀ x, σ x ≠ j := by
  have hoddP : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R ≤ P := (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.oddIdeal_le_divisorIdeal hD hu hroot).trans hIle
  obtain ⟨j, hj⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.exists_parameter_span_eq_oddGenerator hR hD hu hP hoddP hlz hy hrsp
  have hprime : (Ideal.span {algebraMap R (Localization.AtPrime P) z}).IsPrime := by
    rw [← hj]; exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.span_parameter_isPrime (fun j => algebraMap R (Localization.AtPrime P) (y j)) hrsp.1 hrsp.2 j
  have hgen := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.map_divisorIdeal_eq_span_oddGenerator hc hπ hD hu hroot hIle hz hlz hprime
  refine ⟨j, hgen.trans hj.symm, ?_⟩
  have hpp : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z).IsPrime := Ideal.comap_isPrime _ _
  rintro (x | x) hx
  · have h1 := hσz x
    rw [hx, hj] at h1
    obtain ⟨n, hzn, -⟩ := id hz
    have := ((hπcl (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.isHomogeneousIdeal_contractedSpan hR hzn hprime)).2 ⟨x.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_contractedSpan h1⟩) hπ
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.piElement_notMem_contractedSpan hc hπ hD hu hroot hIle hz this
  · have h1 := hσd x
    rw [hx, hj] at h1
    exact hncc D hD x.1 x.2.1 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan P z) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.contractedSpan_mem_minimalPrimes hprime hgen) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.le_contractedSpan h1)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocal.DivisorGenerators
