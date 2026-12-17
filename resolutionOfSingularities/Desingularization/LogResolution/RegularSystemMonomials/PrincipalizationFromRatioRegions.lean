import Desingularization.LogResolution.RegularSystemMonomials.MonomialIdealsAtPoints
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBounds
import Desingularization.SemistableReduction.RegularSncBlowups.ResolutionByOneBlowupFromLocal
import Desingularization.SemistableReduction.RegularSncBlowups.RegularSncBlowupOfNormalizationIdeal
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfPullback
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.LogChartAlgebra.ToricResolution
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.MonomialFactorization.MonomialFactorizationSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

theorem idealOf_comap_eq_pullback {k K : Type u} [Field k] [Field K] [Algebra k K] {S S' : Scheme.{u}} [IsIntegral S]
    [IsIntegral S'] (M : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) (f : S' ⟶ S) (hC : Desingularization.SemistableReduction.SchemeModels.IsCompatible M M' f)
    (I : S.IdealSheafData) (x' : S') :
    M'.idealOfIdealSheaf (I.comap f) (M'.stalkSubalgebra x') = _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) (M'.stalkSubalgebra x') := by
  classical
  have hdom : Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M.stalkSubalgebra (f x')) :=
    Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.dominates_of_isCompatible M M' f hC x'
  have hspec : M'.stalkSubalgebra x' ∈ Desingularization.LogRegularModels.spec (M'.stalkSubalgebra x') := by
    exact Desingularization.SemistableReduction.SchemeModels.StalkSubalgebras.mem_spec_self _
  have hcomap := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.spanIn_germGenerators_comap
    M M' f hC I x'
  
  have hlift : ∀ {T : Set K} {g : K},
      g ∈ Desingularization.LogRegularModels.spanIn (M.stalkSubalgebra (f x')) T →
        g ∈ Desingularization.LogRegularModels.spanIn (M'.stalkSubalgebra x') T := by
    intro T g hg
    unfold Desingularization.LogRegularModels.spanIn at hg ⊢
    simp only [SetLike.mem_coe] at hg ⊢
    induction hg using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      have ha : (a : K) ∈ M'.stalkSubalgebra x' := hdom.1 a.2
      have : a • x = (⟨(a : K), ha⟩ : ↥(M'.stalkSubalgebra x')) • x := by
        simp [Subalgebra.smul_def]
      rw [this]
      exact Submodule.smul_mem _ _ hx
  ext g
  simp only [Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel.idealOfIdealSheaf,
    Desingularization.LogRegularModels.pullback, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hg⟩
    obtain rfl := Desingularization.SemistableReduction.SchemeModels.stalkSubalgebra_injective M' hy
    have hg' : g ∈ Desingularization.LogRegularModels.spanIn (M'.stalkSubalgebra y)
        (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I (f y)) := by
      rw [← hcomap]; exact hg
    unfold Desingularization.LogRegularModels.spanIn at hg' ⊢
    refine Submodule.span_mono ?_ hg'
    intro h hh
    refine ⟨M.stalkSubalgebra (f y), ⟨f y, rfl⟩, hdom, f y, rfl, ?_⟩
    exact Submodule.subset_span hh
  · intro hg
    refine ⟨x', rfl, ?_⟩
    change g ∈ Desingularization.LogRegularModels.spanIn (M'.stalkSubalgebra x')
      (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M' (I.comap f) x')
    rw [hcomap]
    unfold Desingularization.LogRegularModels.spanIn at hg ⊢
    simp only [SetLike.mem_coe] at hg ⊢
    refine (Submodule.span_le.mpr ?_) hg
    rintro h ⟨R, ⟨z, rfl⟩, hRd, y, hy, hh⟩
    have hz : z = f x' :=
      Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k K S M
        (M'.stalkSubalgebra x') z (f x') hspec hRd hdom
    subst hz
    obtain rfl := Desingularization.SemistableReduction.SchemeModels.stalkSubalgebra_injective M hy
    have := hlift (T := Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.germGenerators M I (f x'))
      (g := h) hh
    exact this

theorem existsPrincipalization_of_hasRatioRegionExtension (hE : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (n : ℕ), Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n) : Desingularization.LogResolution.RegularSystemMonomials.EmbeddedResolution.ExistsPrincipalization.{u} := by
  intro k _ _ p _ _ Y f _ _ _ _ hreg I hI
  have : Desingularization.PerfectBaseField k := ⟨inferInstance⟩
  have : QuasiSeparatedSpace Y := AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated f
  have : IsLocallyNoetherian Y := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian f
  
  have hcpt : IsCompact (Set.univ : Set Y) := by
    have := AlgebraicGeometry.QuasiCompact.isCompact_preimage (f := f) Set.univ isOpen_univ isCompact_univ
    simpa using this
  choose U m hU hxU hdim using fun x : Y =>
    Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.exists_isOpen_mem_topologicalKrullDim_le f x
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover U hU (fun x _ => Set.mem_iUnion.2 ⟨x, hxU x⟩)
  have hn : topologicalKrullDim Y ≤ (t.sup m : ℕ) :=
    Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.topologicalKrullDim_le_of_forall_exists_isOpen
      (t.sup m) (fun x => by
        obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
        refine ⟨U y, hU y, hxy, (hdim y).trans ?_⟩
        exact_mod_cast Finset.le_sup hy)
  let _ : Algebra k Y.functionField :=
    (Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.baseFieldToFunctionField f).toAlgebra
  let M₀ := Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.modelOfMorphismToSpec f
  have htr := Desingularization.SemistableReduction.SchemeModels.DegreeZeroModels.trdeg_functionField_le_of_topologicalKrullDim_le
    f (t.sup m) hn
  have hgen : genericPoint Y ∉ I.support :=
    Desingularization.SemistableReduction.SchemeModels.ModelsOfBirational.genericPoint_not_mem_support hI
  have hNF := @Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k _ _
  obtain ⟨J, hNV, hCoh, -, hSNC, hPrinc, -, a, W, hW, M', π, hBl, -, hsupp, hComp, hmem, -, hWreg, hProper, hIso⟩ :=
    Desingularization.LogResolution.SingleBlowupResolution.exists_blowup_le_of_toricResolution k
      (fun m => hE k p m)
      (@Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k _ _)
      M₀ hNF (t.sup m) htr I I (fun x hx => (hx (hreg x)).elim) hgen subset_rfl
  have := hW
  have : LocallyOfFiniteType π := Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hBl
  have : IsLocallyNoetherian W := AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian π
  have hSSP := @Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k _
  have hGP := @Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k _ _
  have hNVP := @Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k _ _
  have hNB := Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
    hSSP hNVP
    (Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties hSSP hGP hNVP)
    hNF (@Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k _ _) hGP hNV hCoh
  refine ⟨a, W, π, hBl, hsupp, hW, hWreg, hProper, hIso, ?_⟩
  intro w
  exact Desingularization.LogResolution.RegularSystemMonomials.isMonomialAt_of_snc_of_principal
    (@Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.sncIffRegularParameters k _ _)
    M' w (I.comap π) _
    (Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hNB.1 (hmem w))
    (idealOf_comap_eq_pullback M₀ M' π hComp I w).symm
    (hSNC _ (hmem w)) (hPrinc _ (hmem w))

end Desingularization.LogResolution.RegularSystemMonomials
