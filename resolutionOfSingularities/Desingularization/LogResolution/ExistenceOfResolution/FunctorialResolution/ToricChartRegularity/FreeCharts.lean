import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.AssociatedMonomials
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.MaximalIdealGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CharacteristicZeroCase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.FreeCharts
open scoped BigOperators
open IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.radical_span_singleton_eq {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (a : K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {a} := by
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} := by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; rw [Submodule.span_eq]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn; rw [h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.regular_of_free_toric_chart (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.FreeToricChartRegular.{u} p := by
  classical
  intro K _ _ _ A r Q e α T hF R hR hαN
  obtain ⟨hloc, hnoeth⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.localRing_noetherian_of_toric_chart p T hR
  have hnu : ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.mixedBase_intLocalizationAtPrime p).1.not_isUnit
  obtain ⟨C, hC⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.boundaryPointsOfToroidalChartGood_of_charZero (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K (fun _ => {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) A p Q e α Fact.out hnu
    (by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast; rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.maximalIdeal_intLocalizationAtPrime_eq_span]; infer_instance) T (fun _ _ => rfl) R hR hαN
  have hAR : A ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR
  have heA : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A := fun q hq => by
    rw [← T.σmono ⟨q, hq⟩]
    show _ ∈ (A : Set K)
    rw [← T.range]; exact ⟨_, rfl⟩
  have hQR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ R := fun q hq => hAR (heA q hq)
  have hM3 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.chart_monomial_units p K A Q e α (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α) T (heA α T.αint.1) (fun R' _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.radical_span_singleton_eq R' _) R hR).2.2
  obtain ⟨na, b, hb, hdec, huniq⟩ := hF
  set I : Finset (Fin na) := Finset.univ.filter (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R) with hIdef
  have hmono : ∀ i ∈ I, ∃ v ∈ C.Q, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e v := by
    intro i _
    refine C.mono _ (hQR _ (hb i)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e _) ?_
    intro x hx
    have hx' : x = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α := hx
    subst hx'
    obtain ⟨n, hn⟩ := T.αint.2 (b i) (hb i)
    refine ⟨hQR α T.αint.1, n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff.2 ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α - b i), hQR _ hn, ?_⟩⟩
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_nsmul, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]; congr 1; abel
  choose! v hvQ u huU hbu using hmono
  have hnotI : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R → i ∉ I := fun i h hi => h (Finset.mem_filter.1 hi).2
  have hone : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  have hrel : ∀ m : Fin na → ℕ, (∀ i, i ∉ I → m i = 0) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (∑ i, m i • b i) = (∏ i, u i ^ m i) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e (∑ i, m i • v i) := by
    intro m hm
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_sum_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.monomial_sum_nsmul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · rw [hbu i hi, mul_pow]
    · rw [hm i hi]; simp
  have hUu : ∀ m : Fin na → ℕ, (∀ i, i ∉ I → m i = 0) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (∏ i, u i ^ m i) := by
    intro m hm
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_prod _ _ fun i _ => ?_
    by_cases hi : i ∈ I
    · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isUnitIn_pow (huU i hi) _
    · rw [hm i hi, pow_zero]; exact hone
  have hLI : LinearIndepOn ℤ v (I : Set (Fin na)) := by
    rw [linearIndepOn_iff]
    intro l hl hl0
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype l (fun i a => a • v i) (fun i => zero_smul ℤ (v i))] at hl0
    have hlI : ∀ i, i ∉ I → l i = 0 := fun i hi => (Finsupp.mem_supported' ℤ l).1 hl i hi
    set n : Fin na → ℕ := fun i => (l i).toNat with hn
    set n' : Fin na → ℕ := fun i => (-l i).toNat with hn'
    have hsum : ∑ i, n i • v i = ∑ i, n' i • v i := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← hl0]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hli : l i = (n i : ℤ) - (n' i : ℤ) := (Int.toNat_sub_toNat_neg (l i)).symm
      rw [hli, sub_smul, natCast_zsmul, natCast_zsmul]
    have hnI : ∀ i, i ∉ I → n i = 0 := fun i hi => by simp [hn, hlI i hi]
    have hnI' : ∀ i, i ∉ I → n' i = 0 := fun i hi => by simp [hn', hlI i hi]
    have hnn := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.exponents_eq_of_associated_monomials hQR hb hdec huniq (fun q hq q' hq' h => (hM3 q hq q' hq').1 h) n n'
      (fun i hi => ⟨hnI i (hnotI i hi), hnI' i (hnotI i hi)⟩)
      ⟨(∏ i, u i ^ n i) * (∏ i, u i ^ n' i)⁻¹, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul (hUu n hnI) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_inv (hUu n' hnI')), by
        rw [hrel n hnI, hrel n' hnI', hsum, mul_assoc, inv_mul_cancel_left₀ (hUu n' hnI').2.1]⟩
    ext i
    have h := congrFun hnn i
    simp only [hn, hn'] at h
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hcard : I.card ≤ C.r := by
    have h := LinearIndependent.fintype_card_le_finrank
      (hLI : LinearIndependent ℤ (fun x : (I : Set (Fin na)) => v x))
    simpa [Module.finrank_fin_fun] using h
  let f : {i // i ∈ I} ⊕ Fin C.c → R :=
    Sum.elim (fun i => ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i), hQR _ (hb i.1)⟩) (fun j => ⟨C.y j, C.yR j⟩)
  have := hloc
  have := hnoeth
  have hmaxl := C.maxl
  have h1 : ∀ x, ((f x : R) : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
    rintro (i | j)
    · exact (Finset.mem_filter.1 i.2).2
    · show C.y j ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R
      rw [hmaxl]; exact Submodule.subset_span (Set.mem_union_right _ ⟨j, rfl⟩)
  have h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (Set.range fun x => ((f x : R) : K)) := by
    rw [hmaxl]
    intro x hx
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn at hx ⊢
    rw [SetLike.mem_coe] at hx ⊢
    refine (Submodule.span_le.2 ?_) hx
    rintro _ (⟨w, hw, hw0, rfl⟩ | ⟨j, rfl⟩)
    · have hmN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R := by
        rw [hmaxl]; exact Submodule.subset_span (Set.mem_union_left _ ⟨w, hw, hw0, rfl⟩)
      obtain ⟨q, hq, u0, hu0, hmq⟩ := hC w hw
      have hnU : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) := fun h => hmN.2 (by rw [hmq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul hu0 h)
      obtain ⟨i, hiN, hsub⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.exists_generator_nonunit_of_not_unit hQR hb hdec q hq hnU
      have hiI : i ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ i, hiN⟩
      have heq : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e w = (u0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q - b i)) * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) := by
        rw [hmq, mul_assoc, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, sub_add_cancel]
      have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (b i) ∈ Submodule.span R (Set.range fun x => ((f x : R) : K)) :=
        Submodule.subset_span ⟨Sum.inl ⟨i, hiI⟩, rfl⟩
      have h3 := Submodule.smul_mem _ (⟨u0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (q - b i), R.mul_mem hu0.1 (hQR _ hsub)⟩ : R) hmem
      rw [Subalgebra.smul_def] at h3
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e w ∈ _
      rw [heq]; exact h3
    · exact Submodule.subset_span ⟨Sum.inr j, rfl⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.isRegularLocalRing_of_card_generators_le f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.span_range_eq_maximalIdeal f h1 h2) (C.r + C.c)
    (by rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega) C.dim

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartRegularity.FreeCharts
