import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.CoordinateMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.GenerationByMonomials
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.SeparableResidueFields
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.WeightZeroMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpanAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightArithmetic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroMaximalIdealSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroPartSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightedMonomialsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.UnramifiedWeightZeroPart
open scoped BigOperators
section
universe u

section
attribute [local instance] Ideal.Quotient.field
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K'']
variable {p : ℕ} {T : K''} {E : Subalgebra k K''} {r : ℕ} {f : K'} (H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates p T E r f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_formallyUnramified_weightZeroPart_away [FaithfulSMul k K'] [FaithfulSMul k K''] (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p)
    {c : K'} (hTS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f) (hp : (p : K'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H) {s1 : K''} (hs1 : s1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E)
    (hs1m : s1 ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H) (hgen : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.IsGeneratedByMonomials H (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E s1)) :
    ∃ t : K'', t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E ∧ t ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H ∧
      ∃ h : Algebra.adjoin k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial H '' {a | a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight H a = 0}) ≤
        _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t)), (Subalgebra.inclusion h).toRingHom.FormallyUnramified := by
  classical
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.ne_zero_of_transcendental hTS.tr
  have hs10 : s1 ≠ 0 := fun h => hs1m (h ▸ (Submodule.span E (Set.range H.x ∪ Set.range H.y)).zero_mem)
  set B0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') E
  set A := Algebra.adjoin k (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial H '' {a | a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight H a = 0})
  have hchiB : ∀ a ∈ _root_.Desingularization.SemistableReduction.BallFamilies.augmentedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.cc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weight H a = 0 → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial H a ∈ B0 := fun a ha hw =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroPart_iff (T := T)).2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.monomial_mem_of_mem_extendedMonoid H le_rfl ha, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_congr hw (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.hasWeight_monomial H hT a)⟩
  have hAB : A ≤ B0 := Algebra.adjoin_le (by rintro _ ⟨a, ⟨ha, hw⟩, rfl⟩; exact hchiB a ha hw)
  let _ : Algebra A B0 := (Subalgebra.inclusion hAB).toRingHom.toAlgebra
  have : IsScalarTower k A B0 := IsScalarTower.of_algebraMap_eq fun x => rfl
  have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H).IsMaximal := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isMaximal_weightZeroMaximal H
  have hmax : (Ideal.span {(p : k)}).IsMaximal := hK.2.2.2.1
  have : PerfectField (k ⧸ Ideal.span {(p : k)}) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.perfectField_quotient_span_prime p hK.2.1 (fun a => hK.2.2.2.2 _ hmax (Ideal.subset_span rfl) a)
  have : Algebra.FiniteType k B0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.finiteType_weightZeroPart hB hTS
  have : Algebra.FiniteType A B0 := Algebra.FiniteType.of_restrictScalars_finiteType k A B0
  have hm : ∀ a ∈ Ideal.span {(p : k)}, algebraMap k B0 a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H := by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroMaximal]
    show algebraMap k K'' (d * p) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H
    rw [map_mul, map_natCast]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mul_mem_coordinateSpan H (E.algebraMap_mem d) hp
  have hsep := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isSeparable_residueField_of_perfectField (A := A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H) (Ideal.span {(p : k)}) hm
  have hg : ∀ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H, ∃ s ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H, s * b ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H).under A).map (algebraMap A B0) := by
    intro b hb
    obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_pow_mul_mem_span_monomials_of_mem_maximal H hB hTS.tr hTS.inv hs1 hs10 hgen b.2 hb
    refine ⟨⟨s1, hs1⟩ ^ n, ?_, ?_⟩
    · rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroMaximal]; push_cast; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.pow_not_mem_maximal H hs1 hs1m n
    · have hGB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMonomialsInMaximal H ⊆ B0 := by
        rintro g ⟨a, ha, hw, rfl, -⟩; exact hchiB a ha hw
      obtain ⟨y, hy, hyeq⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_mem_ideal_span_of_mem_span hGB hn
      have hyb : (⟨s1, hs1⟩ ^ n * b : B0) = y := Subtype.ext (by rw [hyeq]; push_cast; rfl)
      rw [hyb]
      refine (Ideal.span_le.2 ?_) hy
      rintro z ⟨a, ha, hw, hz, hzm⟩
      have hzA : (z : K'') ∈ A := by rw [hz]; exact Algebra.subset_adjoin ⟨a, ⟨ha, hw⟩, rfl⟩
      have hz' : z = algebraMap A B0 ⟨z, hzA⟩ := Subtype.ext rfl
      rw [SetLike.mem_coe, hz']
      apply Ideal.mem_map_of_mem
      show algebraMap A B0 ⟨z, hzA⟩ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroMaximal]
      show (z : K'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.coordinateSpan H
      rw [hz]; exact hzm
  obtain ⟨t, htm, hU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.exists_formallyUnramified_away_of_isSeparable (A := A) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroMaximal H) hsep hg
  have hU' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.formallyUnramified_away_mul hU ⟨s1, hs1⟩
  refine ⟨t, t.2, htm, ?_⟩
  have htne : (t : K'') ≠ 0 := fun h => htm (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.mem_weightZeroMaximal, h]; exact (Submodule.span E _).zero_mem)
  have hst : s1 * t ∈ B0 := B0.mul_mem hs1 t.2
  have hBC : B0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t)) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.weightZeroPart_mono (K' := K') (T := T) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away E _)
  have hAC : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t)) := hAB.trans hBC
  refine ⟨hAC, ?_⟩
  let _ : Algebra B0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t))) := (Subalgebra.inclusion hBC).toRingHom.toAlgebra
  have hloc := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.isLocalization_away hB hT hst (mul_ne_zero hs10 htne) hBC
  have hst' : (⟨s1 * t, hst⟩ : B0) = ⟨s1, hs1⟩ * t := rfl
  rw [hst'] at hloc
  let e := IsLocalization.algEquiv (Submonoid.powers ((⟨s1, hs1⟩ : B0) * t))
    (Localization.Away ((⟨s1, hs1⟩ : B0) * t)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t)))
  let _ : Algebra A (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t))) := (Subalgebra.inclusion hAC).toRingHom.toAlgebra
  have : IsScalarTower A B0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.weightZeroPart (K' := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away E (s1 * t))) := IsScalarTower.of_algebraMap_eq fun x => rfl
  exact Algebra.FormallyUnramified.of_equiv (e.restrictScalars A)

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroMonomialGenerators.UnramifiedWeightZeroPart
