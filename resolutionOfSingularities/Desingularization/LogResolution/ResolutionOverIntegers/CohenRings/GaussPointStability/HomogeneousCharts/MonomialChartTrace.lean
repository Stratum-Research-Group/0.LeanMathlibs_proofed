import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightKernelRank
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BaseNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialChartLogRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Torification Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroDescent
universe u

theorem spanIn_singleton_subset_nonUnitsIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {a : K} (ha : a ∈ nonUnitsIn R) : spanIn R {a} ⊆ nonUnitsIn R := by
  intro z hz
  rw [← hB.nonU_add hL]
  exact Submodule.span_mono (Set.singleton_subset_iff.2 ha) hz

theorem monomialChartTraceIsLogRegular_of_chartAxioms (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hNI : NormalizationInvariant k)
    (hCrit : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG k) (hNorm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsNormalOfAway k) (hGood : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k)
    (hδ : DeltaSuccOverSimpleTranscendental k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialChartTraceIsLogRegular k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hT hTn H g hg R'' hR'' hfR''
  haveI := hW.isDomain; haveI := hW.noeth; haveI := hW.charZero
  have ht := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isTranscendentalOverImage_of_transcendental (k := k) T hT.tr
  have hμ : T ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.ne_zero_of_isTranscendentalOverImage ht
  set A' := monomialChart H g with hA'
  have hEA : E ≤ A' := WeightIdeal.le_monomialChart H hT.inv g
  have hch := (gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit).1
  obtain ⟨r', f', ψ', Q'', hQfg, -, -, hmem', -, -, -⟩ := TorificChartMonoid.isSplitWithOrderUnit_torificChartMonoid H hT.pos g hg
  have hfgA' : A'.FG := TorificChartMonoid.monomialChart_fg H ψ' Q'' g (hch.1.map _) hQfg hmem'
  have hfrA' : IsFractionField A' := TorificChartMonoid.isFractionField_monomialChart H g hT
  have hinvA' : IsWeightInvariant (K' := K') T A' := isWeightInvariant_monomialChart H hμ g
  have hinvB : IsWeightInvariant (K' := K') T (normalization A') := isWeightInvariant_normalization hNI hT.tr hT.top hinvA' hfgA' hfrA'
  have hAB : A' ≤ normalization A' := TorificChartMonoid.le_normalization A'
  obtain ⟨hL'', hLoc''⟩ := hB.spec_iff.1 hR''
  have hBR'' : normalization A' ≤ R'' := hLoc''.1
  have huB : IsUnitIn (normalization A') (T ^ r * IsScalarTower.toAlgHom k K' K'' c) := by
    have e : T ^ r * IsScalarTower.toAlgHom k K' K'' c = algebraMap K' K'' c * T ^ r := mul_comm _ _
    rw [e]; exact InvariantChartLocalization.isUnitIn_of_le (hEA.trans hAB) hT.unit
  have hR₀B : comapBase (K := K') R'' ∈ spec (comapBase (K := K') (normalization A')) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.comap_mem_spec_comap hB (IsScalarTower.toAlgHom k K' K'') T ht (fun x hx => hinvB x hx) hT.pos huB hR''
  set R₀ := comapBase (K := K') R'' with hR₀
  set A₀ := comapBase (K := K') A' with hA₀
  obtain ⟨hL₀, -⟩ := hB.spec_iff.1 hR₀B
  have hA₀R₀ : A₀ ≤ R₀ := fun x hx => hBR'' (hAB hx)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre hL₀ hA₀R₀
  have hR₁' := hR₁
  obtain ⟨P, hP, hR₁P⟩ := hR₁
  haveI := hP
  subst hR₁P
  have hAR₁ : A₀ ≤ localizationAt A₀ P := (hB.spec_iff.1 hR₁').2.1
  have hL₁ : IsLocalSubalgebra (localizationAt A₀ P) := (hB.spec_iff.1 hR₁').1
  obtain ⟨r₀, f₀, ψ, Q₀, hQ₀, hαint, hα2, hmem⟩ := exists_kernel_equiv_toric_prod_orthant H hT.pos g hg
  have hmem0 : KernelChartMonoidSplits H g ψ Q₀ := hmem
  set α := (ψ (boundaryExponent H)).1 with hαdef
  have hψα : ψ.symm (α, 0) = boundaryExponent H := by
    have e : ((ψ (boundaryExponent H)).1, (0 : Fin f₀ → ℤ)) = ψ (boundaryExponent H) := Prod.ext rfl hα2.symm
    rw [hαdef, e, ψ.symm_apply_apply]
  set y := weightZeroCharacter H (boundaryExponent H) with hydef
  have hemα : unitMonomial (chartUnit H ψ) α = y := by rw [unitMonomial_chartUnit, hψα]
  have hα₀Q : ((boundaryExponent H : H.wt.ker) : ExponentLattice H.s H.cc) ∈ torificChartMonoid (positiveOrthant H.s) H.wt g :=
    WeightIdeal.mem_torificChartMonoid_of_mem_extendedMonoid H ⟨fun i => le_trans zero_le_one (H.a₀_pos i), fun _ => le_rfl⟩
  have hyA : y ∈ A₀ := weightZeroCharacter_mem_comapBase H g hα₀Q
  have hy0 : y ≠ 0 := weightZeroCharacter_ne_zero H _
  have hdEA₀ : comapBase (K := K') E ≤ A₀ := comapBase_le_comapBase_monomialChart H g hT.inv
  have huE : IsUnitIn (comapBase (K := K') E) (f / y) := by
    apply Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.isUnitIn_comap (IsScalarTower.toAlgHom k K' K'')
    show IsUnitIn E (algebraMap K' K'' (f / y))
    rw [map_div₀, hydef, algebraMap_weightZeroCharacter]
    exact H.f_eq0
  have hfeq : f = f / y * y := (div_mul_cancel₀ f hy0).symm
  have huP : IsUnitIn (localizationAt A₀ P) (f / y) := InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hAR₁) huE
  have hπR : principalIdeal f (localizationAt A₀ P) = spanIn (localizationAt A₀ P) {unitMonomial (chartUnit H ψ) α} := by
    rw [hemα]; show spanIn _ _ = _
    conv_lhs => rw [hfeq]
    exact TorificChartMonoid.spanIn_singleton_mul_of_isUnitIn hB huP
  have hnotU : ¬ IsUnitIn R₀ f := by
    intro hU
    apply hfR''.2
    refine ⟨hU.1, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hT.f_ne
    · rw [← map_inv₀]; exact hU.2.2
  have hαR : unitMonomial (chartUnit H ψ) α ∈ nonUnitsIn (localizationAt A₀ P) := by
    rw [hemα]
    refine ⟨hAR₁ hyA, fun hU => hnotU ?_⟩
    rw [hfeq]
    exact InvariantChartLocalization.isUnitIn_mul (InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hA₀R₀) huE) (InvariantChartLocalization.isUnitIn_of_le hdom₁.1 hU)
  have hf0'' : algebraMap K' K'' f ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hT.f_ne
  have hdivE : ∀ z : K', algebraMap K' K'' z ∈ spanIn E {algebraMap K' K'' f} → z / f ∈ comapBase (K := K') E := by
    intro z hz
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hz
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    have e : (a : K'') = algebraMap K' K'' (z / f) := by
      rw [map_div₀, ← ha, mul_div_cancel_right₀ _ hf0'']
    show algebraMap K' K'' (z / f) ∈ E
    rw [← e]; exact a.2
  have hpE : p / f ∈ comapBase (K := K') E := by
    refine hdivE p ?_
    rw [map_natCast]; exact hB.span_local.2 (fun R hR => hT.p_mem R hR)
  have htE : ∀ i, algebraMap k K' (t i) / f ∈ comapBase (K := K') E := by
    intro i
    refine hdivE _ ?_
    rw [← IsScalarTower.algebraMap_apply]; exact hB.span_local.2 (fun R hR => hTn R hR i)
  have hmulf : ∀ z : K', z / f ∈ comapBase (K := K') E → z ∈ principalIdeal f (localizationAt A₀ P) := by
    intro z hz
    have hzf : z / f ∈ localizationAt A₀ P := hAR₁ (hdEA₀ hz)
    show z ∈ (Submodule.span (localizationAt A₀ P) {f} : Set K')
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨z / f, hzf⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ _ hT.f_ne
  have hpπ : (p : K') ∈ principalIdeal f (localizationAt A₀ P) := hmulf _ hpE
  have htπ : ∀ i, algebraMap k K' (t i) ∈ principalIdeal f (localizationAt A₀ P) := fun i => hmulf _ (htE i)
  have hQA : ∀ q ∈ Q₀, unitMonomial (chartUnit H ψ) q ∈ A₀ := fun q hq => by
    rw [unitMonomial_chartUnit]; exact weightZeroCharacter_mem_comapBase H g (coe_symm_fst_mem_torificChartMonoid H g ψ Q₀ hmem0 hq)
  have hyA0 : ∀ j, chartParameter H ψ j ∈ A₀ := fun j => weightZeroCharacter_mem_comapBase H g (coe_symm_single_mem_torificChartMonoid H g ψ Q₀ hmem0 j)
  have hyA0' : ∀ i, Fin.append (chartParameter H ψ) (residueGenerator H) i ∈ A₀ := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hyA0 j
    · rw [Fin.append_right]; exact hdEA₀ (residueGenerator_mem_comapBase H j)
  have hfg0 : A₀.FG := comapBase_monomialChart_fg H g ψ Q₀ hT.tr hT.inv hch.1 hQ₀.1 hmem0
  have hfr0 : IsFractionField A₀ := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 x
    exact ⟨a, hdEA₀ ha, b, hdEA₀ hb, hb0, rfl⟩
  have hfA0 : f ∈ A₀ := hEA hT.f_mem
  have hgen : IsGeneratedOn A₀ (principalIdeal f) {f} := ⟨Set.singleton_subset_iff.2 hfA0, fun _ _ => rfl⟩
  obtain ⟨RE, ⟨hRE, hdomE⟩, -⟩ := hB.centre hL'' (hEA.trans (hAB.trans hBR''))
  have hLE : IsLocalSubalgebra RE := (hB.spec_iff.1 hRE).1
  have hfRE : algebraMap K' K'' f ∈ nonUnitsIn RE :=
    ⟨(hB.spec_iff.1 hRE).2.1 hT.f_mem, fun hU => hfR''.2 (InvariantChartLocalization.isUnitIn_of_le hdomE.1 hU)⟩
  have hfP : f ∈ nonUnitsIn (localizationAt A₀ P) := ⟨hAR₁ hfA0, fun hU => hnotU (InvariantChartLocalization.isUnitIn_of_le hdom₁.1 hU)⟩
  have hδ0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A₀ P) (r₀ + (f₀ + H.ny2)) := by
    have hrk := H.rank RE hRE hfRE
    rw [show H.s + H.cc + 1 + H.ny2 = H.s + H.cc + H.ny2 + 1 by ring] at hrk
    have e : r₀ + (f₀ + H.ny2) = H.s + H.cc + H.ny2 := by rw [← rank_add_rank_eq_of_weight_ker_equiv H hT.pos ψ]; ring
    rw [e]
    exact hδ p κ red ee m sb t ph hW K' K'' T hT.tr hT.top A₀ E hfg0 hfr0 hT.chart.1 hT.chart.2.1 (localizationAt A₀ P) hR₁'
      RE hRE (spanIn_singleton_subset_nonUnitsIn hB hL₁ hfP hpπ) (fun i => spanIn_singleton_subset_nonUnitsIn hB hL₁ hfP (htπ i))
      (spanIn_singleton_subset_nonUnitsIn hB hLE hfRE (hT.p_mem RE hRE)) (fun i => spanIn_singleton_subset_nonUnitsIn hB hLE hfRE (hTn RE hRE i)) _ hrk
  have hfxA : f / unitMonomial (chartUnit H ψ) α ∈ A₀ := by rw [hemα]; exact hdEA₀ huE.1
  have hUU := kaehlerDifferential_quotient_mem_span_chart H g ψ Q₀ hT.tr hT.inv hmem0 (unitMonomial (chartUnit H ψ) α) (hQA α hαint.1) hfxA (by rw [hemα]; exact hy0)
    hQA hyA0'
  obtain ⟨s₀, hs₀A, hs₀U, ⟨TC, -⟩, hπs⟩ := hCrit p κ red ee m sb t ph hW K' (principalIdeal f) A₀ P {f} Q₀ (chartUnit H ψ) α
    (Fin.append (chartParameter H ψ) (residueGenerator H)) hp hfg0 hfr0 (Set.finite_singleton _) hgen hQ₀ hαint hQA hyA0' hπR hαR hpπ htπ hδ0
    (fun ω => ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), by rw [map_one, one_smul]; exact hUU ω⟩)
  have hs₀0 : s₀ ≠ 0 := hs₀U.2.1
  have hs₀A' : algebraMap K' K'' s₀ ∈ A' := hs₀A
  have hx₀E : H.χ ((H.a₀, 0, H.b₀) : ExponentLattice H.s H.cc) ∈ E :=
    H.χ_mem _ ⟨fun i => le_trans zero_le_one (H.a₀_pos i), fun _ => le_rfl⟩
  have hyx : algebraMap K' K'' y = H.χ ((H.a₀, 0, H.b₀) : ExponentLattice H.s H.cc) := algebraMap_weightZeroCharacter H _
  have hNup := TorificChartMonoid.isNormal_away_away_monomialChart H hB hT g hg (algebraMap K' K'' s₀) _ hs₀A' hx₀E H.f_eq0
  have hN₂ : IsNormal (away (away A₀ s₀) (unitMonomial (chartUnit H ψ) α)) := by
    have h1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isNormal_comapBase (K' := K') _ hNup
    rw [← hyx, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_away hB _ (by rw [hyx]; exact InvariantChartLocalization.le_away _ _ (hEA hx₀E)) hy0,
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_away hB A' hs₀A' hs₀0] at h1
    rw [hemα]; exact h1
  have hN₁ : IsNormal (away A₀ s₀) := hNorm p κ red ee m sb t ph hW K' (away A₀ s₀) Q₀ (chartUnit H ψ) α hp TC hN₂
  have hdB : comapBase (K := K') (normalization A') ≤ away A₀ s₀ :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_normalization_le hT.tr hinvA' (InvariantChartLocalization.le_away A₀ s₀) hN₁
  have hB₁R₀ : away A₀ s₀ ≤ R₀ := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hA₀R₀ hx
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hdom₁.1 hs₀U.2.2
  have hR₀s : R₀ ∈ spec (away A₀ s₀) := hB.mid hR₀B hdB hB₁R₀
  have hrad : ∀ R' ∈ spec (away A₀ s₀), radicalIn R' (principalIdeal f R') = radicalIn R' {unitMonomial (chartUnit H ψ) α} := by
    intro R' hR'
    rw [hπs R' hR']
    unfold radicalIn; rw [TorificChartMonoid.spanIn_idem]
  have hαR₀ : unitMonomial (chartUnit H ψ) α ∈ nonUnitsIn R₀ := by
    rw [hemα]
    refine ⟨hA₀R₀ hyA, fun hU => hnotU ?_⟩
    rw [hfeq]
    exact InvariantChartLocalization.isUnitIn_mul (InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hA₀R₀) huE) hU
  obtain ⟨C, -⟩ := hGood p κ red ee m sb t ph hW K' (principalIdeal f) (away A₀ s₀) Q₀ (chartUnit H ψ) α hp TC hrad R₀ hR₀s hαR₀
  exact ⟨C⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
