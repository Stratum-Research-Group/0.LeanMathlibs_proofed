import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.MonomialChartDifferentials
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.GradedChartDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartNormality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TranscendenceDegreeDelta
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.HomogeneousCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FrobeniusLiftBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.Torification Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.TorificChartMonoid
universe u

theorem TorificChartMonoid.spanIn_singleton_mul_of_isUnitIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {R : Subalgebra k K} {u x : K} (hu : IsUnitIn R u) :
    spanIn R {u * x} = spanIn R {x} := by
  have hU : IsUnit (⟨u, hu.1⟩ : R) := (hB.isU_iff _).1 hu
  have e : u * x = (⟨u, hu.1⟩ : R) • x := by rw [Subalgebra.smul_def, smul_eq_mul]
  unfold spanIn
  rw [e, Submodule.span_singleton_smul_eq hU]

theorem TorificChartMonoid.spanIn_idem {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (S : Set K) :
    spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn
  rw [Submodule.span_eq]

theorem TorificChartMonoid.le_normalization {k K : Type u} [CommRing k] [Field K] [Algebra k K] (A : Subalgebra k K) :
    A ≤ normalization A := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A)))

theorem monomialChartIsLogRegular_of_toricChartCriterion (k : Type u) [CommRing k] [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k)
    (hCrit : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartCriterionOfFG k) (hNorm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsNormalOfAway k) (hGood : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricChartIsLogRegular k)
    (hδ : DeltaAtConstantOverParameterLocus k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.MonomialChartIsLogRegular k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hT hTn H g hg R'' hR'' hfR''
  haveI := hW.isDomain; haveI := hW.noeth; haveI := hW.charZero
  obtain ⟨r', f', ψ, Q'', hQfg, hQsat, hQgen, hmem0, hα2, hα1, hαu⟩ := isSplitWithOrderUnit_torificChartMonoid H hT.pos g hg
  have hmem : TorificMonoidEqProdNat H ψ Q'' g := hmem0
  set α := (ψ ((H.a₀, 0, 0) : ExponentLattice H.s H.cc)).1 with hαdef
  have hψa : ψ ((H.a₀, 0, 0) : ExponentLattice H.s H.cc) = (α, 0) := Prod.ext rfl hα2
  set x₀ := H.χ ((H.a₀, 0, 0) : ExponentLattice H.s H.cc) with hx₀def
  have hxα : unitMonomial (chartUnit H ψ) α = x₀ := by rw [unitMonomial_chartUnit, ← hψa, AddEquiv.symm_apply_apply]
  have hLeMonomialChart : E ≤ monomialChart H g := WeightIdeal.le_monomialChart H hT.inv g
  have hx₀E : x₀ ∈ E := H.χ_mem _ ⟨fun i => le_trans zero_le_one (H.a₀_pos i), fun _ => le_rfl⟩
  have hfx : IsUnitIn E (algebraMap K' K'' f / x₀) := H.f_eq
  have hx₀ne : x₀ ≠ 0 := H.χ_ne _
  have hfeq : algebraMap K' K'' f = algebraMap K' K'' f / x₀ * x₀ := by field_simp
  obtain ⟨hL'', hLoc''⟩ := hB.spec_iff.1 hR''
  set A' := monomialChart H g with hA'
  have hAR'' : A' ≤ R'' := (TorificChartMonoid.le_normalization _).trans hLoc''.1
  obtain ⟨R₀, ⟨hR₀, hdom₀⟩, -⟩ := hB.centre hL'' hAR''
  have hR₀' := hR₀
  obtain ⟨hL₀, hLoc₀⟩ := hB.spec_iff.1 hR₀
  obtain ⟨P, hP, hR₀P⟩ := hR₀
  haveI := hP
  have hAR₀ : A' ≤ R₀ := hLoc₀.1
  have hsub : ∀ {R : Subalgebra k K''}, IsLocalSubalgebra R → ∀ {a : K''}, a ∈ nonUnitsIn R → spanIn R {a} ⊆ nonUnitsIn R := by
    intro R hL a ha z hz
    rw [← hB.nonU_add hL]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ha) hz
  have hfg : A'.FG := by
    have hch := (gradedChartDecomposition_of_chartAxioms k hB K' K'' T E r c hT.tr hT.pos hT.chart hT.inv hT.unit).1
    exact monomialChart_fg H ψ Q'' g (hch.1.map _) hQfg hmem
  have hfrac : IsFractionField A' := isFractionField_monomialChart H g hT
  have hfA : algebraMap K' K'' f ∈ A' := hLeMonomialChart hT.f_mem
  have hgen : IsGeneratedOn A' (principalIdeal (algebraMap K' K'' f)) {algebraMap K' K'' f} :=
    ⟨Set.singleton_subset_iff.2 hfA, fun _ _ => rfl⟩
  have hQA : ∀ q ∈ Q'', unitMonomial (chartUnit H ψ) q ∈ A' := fun q hq => by
    rw [unitMonomial_chartUnit]; exact character_mem_monomialChart H g (symm_fst_mem_torificChartMonoid H ψ Q'' g hmem hq)
  have hyA : ∀ j, chartParameter H ψ j ∈ A' := fun j => character_mem_monomialChart H g (symm_single_mem_torificChartMonoid H ψ Q'' g hmem j)
  have hyA' : ∀ i, Fin.append (chartParameter H ψ) H.y'' i ∈ A' := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact hyA j
    · rw [Fin.append_right]
      obtain ⟨-, hM, -⟩ := H.differentialsSpanned
      exact hLeMonomialChart (WeightIdeal.weightZeroPart_le E (hM (Or.inr ⟨j, rfl⟩)))
  have huR₀ : IsUnitIn R₀ (algebraMap K' K'' f / x₀) := InvariantChartLocalization.isUnitIn_of_le (hLeMonomialChart.trans hAR₀) hfx
  have hπR : principalIdeal (algebraMap K' K'' f) (localizationAt A' P) = spanIn (localizationAt A' P) {unitMonomial (chartUnit H ψ) α} := by
    rw [← hR₀P, hxα]; show spanIn _ _ = _
    conv_lhs => rw [hfeq]
    exact TorificChartMonoid.spanIn_singleton_mul_of_isUnitIn hB huR₀
  have hαR : unitMonomial (chartUnit H ψ) α ∈ nonUnitsIn (localizationAt A' P) := by
    rw [← hR₀P, hxα]
    refine ⟨hAR₀ (hLeMonomialChart hx₀E), fun hU => hfR''.2 ?_⟩
    rw [hfeq]
    exact InvariantChartLocalization.isUnitIn_mul (InvariantChartLocalization.isUnitIn_of_le hdom₀.1 huR₀) (InvariantChartLocalization.isUnitIn_of_le hdom₀.1 hU)
  obtain ⟨R₁, ⟨hR₁, hdom₁⟩, -⟩ := hB.centre hL₀ (hLeMonomialChart.trans hAR₀)
  have hL₁ : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁).1
  have hpπ : (p : K'') ∈ principalIdeal (algebraMap K' K'' f) (localizationAt A' P) := by
    rw [← hR₀P]
    exact WeightIdealProduct.spanIn_subset_spanIn_of_le hdom₁.1 (hT.p_mem R₁ hR₁)
  have htπ : ∀ i, algebraMap k K'' (t i) ∈ principalIdeal (algebraMap K' K'' f) (localizationAt A' P) := by
    intro i
    rw [← hR₀P]
    exact WeightIdealProduct.spanIn_subset_spanIn_of_le hdom₁.1 (hTn R₁ hR₁ i)
  have hfR₀ : algebraMap K' K'' f ∈ nonUnitsIn R₀ :=
    ⟨hAR₀ hfA, fun hU => hfR''.2 (InvariantChartLocalization.isUnitIn_of_le hdom₀.1 hU)⟩
  have hfR₁ : algebraMap K' K'' f ∈ nonUnitsIn R₁ :=
    ⟨(hB.spec_iff.1 hR₁).2.1 hT.f_mem, fun hU => hfR₀.2 (InvariantChartLocalization.isUnitIn_of_le hdom₁.1 hU)⟩
  have hδ' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p (localizationAt A' P) (r' + (f' + H.ny2)) := by
    have e : r' + (f' + H.ny2) = H.s + H.cc + 1 + H.ny2 := by
      have h := ψ.toIntLinearEquiv.finrank_eq
      first
        | (simp [ExponentLattice] at h; omega)
        | (simp at h; omega)
        | (simp only [_root_.Desingularization.LogResolution.Torification.ExponentLattice, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self,
            Module.finrank_pi, Fintype.card_fin] at h; omega)
    rw [e, ← hR₀P]
    exact hδ p κ red ee m sb t ph hW K'' E A' hT.chart.1 hT.chart.2.1 hfg hfrac R₁ hR₁ R₀ hR₀'
      (hsub hL₁ hfR₁ (hT.p_mem R₁ hR₁)) (fun i => hsub hL₁ hfR₁ (hTn R₁ hR₁ i))
      (hsub hL₀ hfR₀ (by rw [hR₀P]; exact hpπ)) (fun i => hsub hL₀ hfR₀ (by rw [hR₀P]; exact htπ i))
      _ (H.rank R₁ hR₁ hfR₁)
  have hfxA : algebraMap K' K'' f / unitMonomial (chartUnit H ψ) α ∈ A' := by rw [hxα]; exact hLeMonomialChart hfx.1
  have hUU := kaehlerDifferential_quotient_mem_span_D_generators H ψ Q'' g hT hmem (unitMonomial (chartUnit H ψ) α) (hQA α hα1) hfxA (by rw [hxα]; exact hx₀ne) hQA hyA'
  obtain ⟨s₁, hs₁A, hs₁U, ⟨TC, -⟩, hπs⟩ := hCrit p κ red ee m sb t ph hW K'' (principalIdeal (algebraMap K' K'' f)) A' P
    {algebraMap K' K'' f} Q'' (chartUnit H ψ) α (Fin.append (chartParameter H ψ) H.y'') hp hfg hfrac (Set.finite_singleton _) hgen
    ⟨hQfg, hQsat, hQgen⟩ ⟨hα1, hαu⟩ hQA hyA' hπR hαR hpπ htπ hδ'
    (fun ω => ⟨1, fun h1 => hP.ne_top ((Ideal.eq_top_iff_one _).2 h1), by rw [map_one, one_smul]; exact hUU ω⟩)
  have hN₂ : IsNormal (away (away A' s₁) (unitMonomial (chartUnit H ψ) α)) := by
    rw [hxα]; exact isNormal_away_away_monomialChart H hB hT g hg s₁ x₀ hs₁A hx₀E hfx
  have hN₁ : IsNormal (away A' s₁) := hNorm p κ red ee m sb t ph hW K'' (away A' s₁) Q'' (chartUnit H ψ) α hp TC hN₂
  have hNB : normalization A' ≤ away A' s₁ := WeightIdealProduct.normalization_le (InvariantChartLocalization.le_away A' s₁) hN₁
  have hB₁R'' : away A' s₁ ≤ R'' := by
    apply Algebra.adjoin_le
    rintro x (hx | hx)
    · exact hAR'' hx
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; rw [← hR₀P] at hs₁U; exact hdom₀.1 hs₁U.2.2
  have hR''B : R'' ∈ spec (away A' s₁) := hB.mid hR'' hNB hB₁R''
  have hrad : ∀ R' ∈ spec (away A' s₁), radicalIn R' (principalIdeal (algebraMap K' K'' f) R') = radicalIn R' {unitMonomial (chartUnit H ψ) α} := by
    intro R' hR'
    rw [hπs R' hR']
    unfold radicalIn; rw [TorificChartMonoid.spanIn_idem]
  have hαR'' : unitMonomial (chartUnit H ψ) α ∈ nonUnitsIn R'' := by
    rw [hxα]
    refine ⟨hAR'' (hLeMonomialChart hx₀E), fun hU => hfR''.2 ?_⟩
    rw [hfeq]
    exact InvariantChartLocalization.isUnitIn_mul (InvariantChartLocalization.isUnitIn_of_le (hLeMonomialChart.trans hAR'') hfx) hU
  obtain ⟨C, -⟩ := hGood p κ red ee m sb t ph hW K'' (principalIdeal (algebraMap K' K'' f)) (away A' s₁) Q'' (chartUnit H ψ) α
    hp TC hrad R'' hR''B hαR''
  exact ⟨C⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
