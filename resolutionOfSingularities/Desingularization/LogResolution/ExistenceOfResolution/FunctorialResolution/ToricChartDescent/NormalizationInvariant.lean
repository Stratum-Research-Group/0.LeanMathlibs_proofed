import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CharacteristicZeroCase
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.UnramifiedChartExistence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.FiniteGenerationOfChart
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.NormalityAway
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.SpanIdempotence
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.ExtendedMonoidCharacters
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplitting
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.RankOfWeightKernel
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.ToricPolynomialEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.WeightInvariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.BaseNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.HomogeneousChartDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.InvariantChartAway
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.PositiveOrthantMonomialsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.SpecComap
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacter
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCharacterSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.WeightZeroCoefficient
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.NormalizationInvariant
open scoped BigOperators
section
universe u

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.DescentToToricChart : Prop := ∀ (K' K'' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Field K''] [Algebra k K'']
  [FaithfulSMul k K''] [Algebra K' K''] [IsScalarTower k K' K''] (p : ℕ) (T : K'') (E : Subalgebra k K'') (r : ℕ)
  (c f : K'), _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsMixedCharBase k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartSetting p T E r c f → ∀ H : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousChartData p T E r f, ∀ g, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightGenerators H g →
  ∀ R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g)), algebraMap K' K'' f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R'' →
    ∃ (A : Subalgebra k K') (r : ℕ) (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → K'ˣ) (α : Fin r → ℤ)
      (_ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α), (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' {f}) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.descent_to_toric_chart_of_normalization_invariant (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hNI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant k) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.DescentToToricChart k := by
  intro K' K'' _ _ _ _ _ _ _ _ p T E r c f hK hT H g hg R'' hR'' hfR''
  obtain ⟨⟨hdomk, hnoeth, hchar⟩, hpp, hpu, hPU, -⟩ := hK
  haveI := hdomk; haveI := hnoeth; haveI := hchar
  have ht := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isTranscendentalOverImage_of_transcendental (k := k) T hT.tr
  have hμ : T ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.ne_zero_of_isTranscendentalOverImage ht
  set A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.blowupChart H g with hA'
  have hEA : E ≤ A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.le_blowupChart H hT.inv g
  have hch := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit).1
  obtain ⟨r', f', ψ', Q'', hQfg, -, -, hmem', -, -, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.isSplitWithOrderUnit_torificChartMonoid H hT.pos g hg
  have hfgA' : A'.FG := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.blowupChart_fg H ψ' Q'' g (hch.1.map _) hQfg hmem'
  have hfrA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.isFractionField_blowupChart H g hT
  have hinvA' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isWeightInvariant_blowupChart H hμ g
  have hinvB : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.IsWeightInvariant (K' := K') T (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A') := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isWeightInvariant_normalization hNI hT.tr hT.top hinvA' hfgA' hfrA'
  have hAB : A' ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.le_normalization A'
  obtain ⟨-, hLoc''⟩ := hB.spec_iff.1 hR''
  have hBR'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A' ≤ R'' := hLoc''.1
  have huB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A') (T ^ r * IsScalarTower.toAlgHom k K' K'' c) := by
    have e : T ^ r * IsScalarTower.toAlgHom k K' K'' c = algebraMap K' K'' c * T ^ r := mul_comm _ _
    rw [e]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le (hEA.trans hAB) hT.unit
  have hR₀B : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A')) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.comap_mem_spec_comap hB (IsScalarTower.toAlgHom k K' K'') T ht (fun x hx => hinvB x hx) hT.pos huB hR''
  set R₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' with hR₀
  set A₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') A' with hA₀
  obtain ⟨hL₀, -⟩ := hB.spec_iff.1 hR₀B
  have hA₀R₀ : A₀ ≤ R₀ := fun x hx => hBR'' (hAB hx)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre hL₀ hA₀R₀
  have hR₁' := hR₁
  obtain ⟨P, hP, hR₁P⟩ := hR₁
  haveI := hP
  subst hR₁P
  have hAR₁ : A₀ ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P := (hB.spec_iff.1 hR₁').2.1
  obtain ⟨r₀, f₀, ψ, Q₀, hQ₀, hαint, hα2, hmem⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.exists_split_weightZeroExponent H hT.pos g hg
  have hmem0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.KernelChartMonoidSplits H g ψ Q₀ := hmem
  set α := (ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H)).1 with hαdef
  have hψα : ψ.symm (α, 0) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H := by
    have e : ((ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H)).1, (0 : Fin f₀ → ℤ)) = ψ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H) := Prod.ext rfl hα2.symm
    rw [hαdef, e, ψ.symm_apply_apply]
  set y := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter H (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H) with hydef
  have hemα : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α = y := by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.unitMonomial_weightZeroUnitBasis, hψα]
  have hα₀Q : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroExponent H : H.wt.ker) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ _root_.Desingularization.SemistableReduction.BallFamilies.torificChartMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.positiveOrthant H.s) H.wt g :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightIdealProduct.mem_toricChartMonoid_of_mem_extendedMonoid H ⟨fun i => le_trans zero_le_one (H.a₀_pos i), fun _ => le_rfl⟩
  have hyA : y ∈ A₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_comapBase H g hα₀Q
  have hy0 : y ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_ne_zero H _
  have hdEA₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') E ≤ A₀ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_le_comapBase_blowupChart H g hT.inv
  have huE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') E) (f / y) := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.GradedLocalization.isUnitIn_comap (IsScalarTower.toAlgHom k K' K'')
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn E (algebraMap K' K'' (f / y))
    rw [map_div₀, hydef, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.algebraMap_weightZeroCharacter]
    exact H.f_eq0
  have hfeq : f = f / y * y := (div_mul_cancel₀ f hy0).symm
  have huP : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) (f / y) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hAR₁) huE
  have hπR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal f (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α} := by
    rw [hemα]; show _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn _ _ = _
    conv_lhs => rw [hfeq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.spanIn_singleton_mul_of_isUnitIn hB huP
  have hnotU : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R₀ f := by
    intro hU
    apply hfR''.2
    refine ⟨hU.1, ?_, ?_⟩
    · rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hT.f_ne
    · rw [← map_inv₀]; exact hU.2.2
  have hαR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) := by
    rw [hemα]
    refine ⟨hAR₁ hyA, fun hU => hnotU ?_⟩
    rw [hfeq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hA₀R₀) huE) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le hdom₁.1 hU)
  have hf0'' : algebraMap K' K'' f ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap K' K'').injective]; exact hT.f_ne
  have hpE : p / f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') E := by
    have h1 : (p : K'') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn E {algebraMap K' K'' f} := hB.span_local.2 (fun R hR => hT.p_mem R hR)
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    rw [Subalgebra.smul_def, smul_eq_mul] at ha
    have e : (a : K'') = algebraMap K' K'' (p / f) := by
      rw [map_div₀, map_natCast, ← ha, mul_div_cancel_right₀ _ hf0'']
    show algebraMap K' K'' (p / f) ∈ E
    rw [← e]; exact a.2
  have hpπ : (p : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal f (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) := by
    have hpf : p / f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P := hAR₁ (hdEA₀ hpE)
    show (p : K') ∈ (Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A₀ P) {f} : Set K')
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨p / f, hpf⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact div_mul_cancel₀ _ hT.f_ne
  have hQA : ∀ q ∈ Q₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) q ∈ A₀ := fun q hq => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.unitMonomial_weightZeroUnitBasis]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_comapBase H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_symm_fst_mem_torificChartMonoid H g ψ Q₀ hmem0 hq)
  have hyA0 : ∀ j, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams H ψ j ∈ A₀ := fun j => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroCharacter_mem_comapBase H g (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.coe_symm_single_mem_torificChartMonoid H g ψ Q₀ hmem0 j)
  have hfg0 : A₀.FG := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_blowupChart_fg H g ψ Q₀ hT.tr hT.inv hch.1 hQ₀.1 hmem0
  have hfr0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsFractionField A₀ := fun x => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hch.2.1 x
    exact ⟨a, hdEA₀ ha, b, hdEA₀ hb, hb0, rfl⟩
  have hfA0 : f ∈ A₀ := hEA hT.f_mem
  have hgen : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsGeneratedOn A₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal f) {f} := ⟨Set.singleton_subset_iff.2 hfA0, fun _ _ => rfl⟩
  obtain ⟨s₀, hs₀A, hs₀U, ⟨TC, -⟩, hπs⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.existsToroidalChartOfUnramified_of_charZero k K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal f) A₀ P {f} p Q₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroParams H ψ) hpp hpu hPU hfg0 hfr0 (Set.finite_singleton _) hgen hQ₀ hαint hQA hyA0 hπR hαR hpπ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.rank_add_rank_eq_trdeg_add_one H hT ψ)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval H g ψ Q₀ hmem0) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricConst H g ψ Q₀ hmem0) (fun q => by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_toricMonomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.unitMonomial_weightZeroUnitBasis]) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.toricPolynomialEval_X H g ψ Q₀ hmem0)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isUnramifiedAt_toricPolynomialEval H g ψ Q₀ hT.tr hT.inv hmem0 P)
  have hs₀0 : s₀ ≠ 0 := hs₀U.2.1
  have hs₀A' : algebraMap K' K'' s₀ ∈ A' := hs₀A
  have hx₀E : H.χ ((H.a₀, 0, H.b₀) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) ∈ E :=
    H.χ_mem _ ⟨fun i => le_trans zero_le_one (H.a₀_pos i), fun _ => le_rfl⟩
  have hyx : algebraMap K' K'' y = H.χ ((H.a₀, 0, H.b₀) : _root_.Desingularization.SemistableReduction.BallFamilies.ExponentLattice H.s H.cc) := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.algebraMap_weightZeroCharacter H _
  have hNup := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.isNormal_away_away_blowupChart H hB hT g hg (algebraMap K' K'' s₀) _ hs₀A' hx₀E H.f_eq0
  have hN₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α)) := by
    have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.isNormal_comapBase (K' := K') _ hNup
    rw [← hyx, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_away hB _ (by rw [hyx]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away _ _ (hEA hx₀E)) hy0,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_away hB A' hs₀A' hs₀0] at h1
    rw [hemα]; exact h1
  have hN₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.normal_of_toroidalChart_of_charZero' k K' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀) p Q₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α hpp hpu hPU TC hN₂
  have hdB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization A') ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.comapBase_normalization_le hT.tr hinvA' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.le_away A₀ s₀) hN₁
  have hB₁R₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀ ≤ R₀ := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hA₀R₀ hx
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hdom₁.1 hs₀U.2.2
  have hR₀s : R₀ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀) := hB.mid hR₀B hdB hB₁R₀
  have hrad : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.principalIdeal f R') = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α} := by
    intro R' hR'
    rw [hπs R' hR']
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.PositiveOrthantMonomials.spanIn_idem]
  have hαR₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ) α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R₀ := by
    rw [hemα]
    refine ⟨hA₀R₀ hyA, fun hU => hnotU ?_⟩
    rw [hfeq]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.InvariantChartLocalization.isUnitIn_of_le (hdEA₀.trans hA₀R₀) huE) hU
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away A₀ s₀, _, Q₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.WeightZeroCharacter.weightZeroUnitBasis H ψ, α, TC, hrad, hR₀s, hαR₀⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToricChartDescent.NormalizationInvariant
