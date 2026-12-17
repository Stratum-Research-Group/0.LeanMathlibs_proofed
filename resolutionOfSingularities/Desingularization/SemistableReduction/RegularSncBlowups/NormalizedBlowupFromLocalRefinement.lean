import Desingularization.SemistableReduction.RegularSncBlowups.GlobalNormalizedBlowups.NormalizationIdealRegularSnc
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.NormalizedBlowupModels.ToricLogRegularity
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDomination
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModel
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedOfRegular
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedVarietySpace
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphism
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParameters
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkRegularIntegrallyClosed
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SchemeModels.AffineCharts.CoherenceOfIdealSheaves
import Desingularization.SemistableReduction.SchemeModels.BlowupModelIsoOffCenter
import Desingularization.SemistableReduction.SchemeModels.Domination.GermGeneratorsAndPullbacks
import Desingularization.SemistableReduction.SchemeModels.Domination.NormalizedBlowupModels
import Desingularization.SemistableReduction.SchemeModels.DominationPredicatesHold
import Desingularization.SemistableReduction.SchemeModels.GradedFrames.InitialFrameOfModel
import Desingularization.SemistableReduction.SchemeModels.ModelProperties
import Desingularization.SemistableReduction.SchemeModels.Normalization.IsoOverNormalLocus
import Desingularization.SemistableReduction.SchemeModels.Normalization.StalksOfNormalizationModel
import Desingularization.SemistableReduction.SchemeModels.RegularNormalCrossingsModel
import Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.IdealSheafOfPullback
import Desingularization.SemistableReduction.SchemeModels.ValuationCenters.ExistenceOfCenters
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.SemistableReduction.RegularSncBlowups
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SchemeModels
universe u

def ExistsNormalizedBlowupRegularSncOfTrdegLE (k : Type u) [Field k] (n : ℕ) : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X₀ : Scheme.{u})
  [IsIntegral X₀] [QuasiSeparatedSpace X₀] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (I₀ : X₀.IdealSheafData),
  Algebra.trdeg k K ≤ n → (∀ x, ¬ IsRegularLocalRing (X₀.presheaf.stalk x) → x ∈ I₀.support) →
  genericPoint X₀ ∉ I₀.support →
  ∃ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsNormalVariety (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks ∧ _root_.Desingularization.LogRegularModels.IsCoherentIdeal (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, IsRegularLocalRing R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    (∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks J, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R') ∧
    ∀ R ∈ (Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF).spaceOfStalks, (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R → (1 : K) ∈ J R

private theorem isCoherentIdeal_congr_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, J R = J' R) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J' := by
  unfold _root_.Desingularization.LogRegularModels.IsCoherentIdeal at hJ ⊢
  intro A hA hAW
  obtain ⟨S, h1, h2, h3, h4⟩ := hJ A hA hAW
  exact ⟨S, h1, h2, h3, fun R hR => (h R (hAW hR)).symm.trans (h4 R hR)⟩

private theorem isRegularWithNormalCrossings_congr_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : π R = π' R)
    (hπ : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π R) : _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π' R := by
  unfold _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings at hπ ⊢
  rw [← h]
  exact hπ

private theorem spanIn_spanIn_singleton_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R R' : Subalgebra k K} (hle : R ≤ R') (g : K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R {g}) = _root_.Desingularization.LogRegularModels.spanIn R' {g} := by
  apply Set.Subset.antisymm
  · exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.spanIn_subset_spanIn (Desingularization.SemistableReduction.SchemeModels.SectionSubalgebras.spanIn_subset_of_le hle)
  · exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.spanIn_subset_spanIn (Set.singleton_subset_iff.mpr
      (Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_spanIn_of_mem (Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_spanIn_of_mem (Set.mem_singleton g))))

private theorem one_mem_pullback_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' R₀ : Subalgebra k K}
    (hR₀ : R₀ ∈ W) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₀) (h1 : (1 : K) ∈ J R₀) :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback W J R' := by
  rw [_root_.Desingularization.LogRegularModels.pullback.eq_1]
  exact Desingularization.SemistableReduction.SchemeModels.AffineCharts.mem_spanIn_of_mem ⟨R₀, hR₀, hd, h1⟩

private theorem one_mem_extendByClosure_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {V : _root_.Desingularization.LogRegularModels.Model k K} {Q : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : ∀ R' ∈ V, R ≤ R' → (1 : K) ∈ Q R') : (1 : K) ∈ _root_.Desingularization.LogRegularModels.extendByClosure V Q R := by
  rw [_root_.Desingularization.LogRegularModels.extendByClosure.eq_1]
  exact ⟨R.one_mem, h⟩

private theorem one_mem_mulIdeal_powIdeal_aux {k K : Type u} [Field k] [Field K] [Algebra k K]
    {P J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (d : ℕ) {R : Subalgebra k K} (hP : (1 : K) ∈ P R) (hJ : (1 : K) ∈ J R) :
    (1 : K) ∈ Desingularization.SemistableReduction.BallPresentations.mulIdeal
      (Desingularization.SemistableReduction.BallPresentations.powIdeal P d) J R := by
  rw [Desingularization.SemistableReduction.BallPresentations.mulIdeal.eq_1]
  refine GlobalNormalizedBlowups.one_mem_spanIn_products ?_ hJ
  rw [Desingularization.SemistableReduction.BallPresentations.powIdeal.eq_1]
  exact GlobalNormalizedBlowups.one_mem_span_pow hP d

open GlobalNormalizedBlowups in
theorem existsNormalizedBlowupRegularSnc_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.RegularSncBlowups.ExistsNormalizedBlowupRegularSncOfTrdegLE k n := by
  intro K _ _ X₀ _ _ M₀ hNF I₀ htr hsupp hgen
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hDDP := Desingularization.SemistableReduction.SchemeModels.dominationDeterminesPoint k
  have hSS := Desingularization.SemistableReduction.SchemeModels.isLocalRing_stalkSubalgebra k
  have hCC := Desingularization.SemistableReduction.SchemeModels.compatible_under_composition k
  have hBIOC := Desingularization.SemistableReduction.SchemeModels.existsBlowupModelIsoOffCenter k hDDP hSS
  have hNMI := Desingularization.SemistableReduction.SchemeModels.existsNormalizationModelIsoOverNormalLocus k hNF
  have hIP := Desingularization.SemistableReduction.SchemeModels.existsIdealSheafOfPullback k
  have hNE := Desingularization.SemistableReduction.SchemeModels.notMemSupportOfOneMemIdeal k
  have hSRI := Desingularization.SemistableReduction.SchemeModels.stalkRegularIntegrallyClosedIff k
  have hICR := Desingularization.SemistableReduction.SchemeModels.isIntegrallyClosed_of_isRegular k
  have hIV := Desingularization.SemistableReduction.SchemeModels.isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hB
  have hIOC := Desingularization.SemistableReduction.SchemeModels.idealOfIdealSheafCoherent k hB
  have hNEB := Desingularization.SemistableReduction.SchemeModels.normalizedBlowup_eq_normalizationBlowup k
  have hSIRP := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.sncIffRegularParameters k hB
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
  have hGood := Desingularization.SemistableReduction.SchemeModels.goodOfRegularUnitIdeal_of_sncIffRegularParameters k hSIRP
  have hROS := Desingularization.SemistableReduction.SchemeModels.regularOfStrictNormalCrossings_of_sncIffRegularParameters k hSIRP
  have hIFM := Desingularization.SemistableReduction.SchemeModels.existsInitialFrameOfModel k hIV hGood
  have hNBV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupIsVariety k
  have hEVC := Desingularization.SemistableReduction.SchemeModels.existsValuationCenter k
  have hRNC := Desingularization.SemistableReduction.SchemeModels.regularNormalCrossingsModelOfInitialFrame k hNBV hTR hEVC hROS
  have hV := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hI := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hIC := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hNCD := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k
  have hNBP := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupProperties k
  have hCE : Desingularization.SemistableReduction.BirationalAlgebra.ClosureExtensionProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.closureExtensionProperties k
  have hComp : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupComp k := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupComp k hB hV hI hIC hNCD hNBP hCE
  set N := Desingularization.SemistableReduction.SchemeModels.Normalization.normalizationModel M₀ hNF with hNdef
  have hNic : ∀ y, IsIntegrallyClosed (N.stalkSubalgebra y) :=
    Desingularization.SemistableReduction.SchemeModels.Normalization.isIntegrallyClosed_stalkSubalgebra_normalizationModel M₀ hNF
  have hW : _root_.Desingularization.LogRegularModels.IsNormalVariety N.spaceOfStalks := hIV K _ N hNic
  have hcompat : Desingularization.SemistableReduction.SchemeModels.IsCompatible M₀ N
      (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀) := by
    intro x' a
    exact Desingularization.SemistableReduction.SchemeModels.Normalization.stalkToField_normalizationModel_stalkMap M₀ hNF x' a
  have hI₀ne : I₀ ≠ ⊥ := by
    rintro rfl
    exact hgen (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  obtain ⟨I₁, hI₁ne, hI₁⟩ := hIP K X₀ _ M₀ N _ I₀ hI₀ne hcompat
  set π₀ := _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) with hπ₀
  set πN := N.idealOfIdealSheaf I₁ with hπN
  have hπNc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal N.spaceOfStalks πN := hIOC K _ N I₁ hI₁ne hW
  have hWopen : _root_.Desingularization.LogRegularModels.IsOpenSubspace N.spaceOfStalks N.spaceOfStalks :=
    isOpenIn_self hV hW
  obtain ⟨S₁, _, M₁, f₁, -, hcomp₁, -, hsp₁, hdom₁, hic₁, hpr₁, heq₁⟩ :=
    Desingularization.SemistableReduction.SchemeModels.Domination.exists_normalizedBlowup_model hBIOC hNMI hCC hSS hDDP N I₁ hI₁ne ⊥
      (fun x hx => absurd hx (by simp))
  have hX1 : M₁.spaceOfStalks = _root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN := by
    rw [hsp₁]
    refine (hNEB K _ _ ?_ ?_).symm
    · rintro R ⟨y, rfl⟩
      exact hSS K _ N y
    · intro R hR
      exact ⟨πN R, (hI.3 hWopen hπNc hR).1, (hI.3 hWopen hπNc hR).2.1.symm⟩
  obtain ⟨I₂, hI₂ne, hI₂⟩ := hIP K _ S₁ N M₁ f₁ I₁ hI₁ne hcomp₁
  have hM1n : _root_.Desingularization.LogRegularModels.IsNormalVariety M₁.spaceOfStalks := hIV K _ M₁ hic₁
  have hcohF : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M₁.spaceOfStalks (M₁.idealOfIdealSheaf I₂) :=
    hIOC K _ M₁ I₂ hI₂ne hM1n
  have hprF : ∀ x, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (M₁.idealOfIdealSheaf I₂) (M₁.stalkSubalgebra x) := by
    intro x
    have h := hpr₁ x
    unfold Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt at h ⊢
    rw [hI₂ x]
    exact h
  have hregN : ∀ y, (1 : K) ∈ πN (N.stalkSubalgebra y) → IsRegularLocalRing (N.stalkSubalgebra y) := by
    intro y hy
    rw [hI₁ y] at hy
    have hd := Desingularization.SemistableReduction.SchemeModels.Normalization.dominates_normalizationModel M₀ hNF y
    have h1 := Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_one_mem_pullback M₀ hDDP hSS N I₀ hd hy
    have hns := hNE K X₀ M₀ I₀ _ h1
    have hr0 : IsRegularLocalRing (X₀.presheaf.stalk (Desingularization.SemistableReduction.SchemeModels.Normalization.fromNormalization X₀ y)) := by
      by_contra h
      exact hns (hsupp _ h)
    have hr1 := ((hSRI K X₀ M₀ _).1).1 hr0
    have he := Desingularization.SemistableReduction.SchemeModels.Normalization.stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed M₀ hNF y (hICR K X₀ M₀ _ hr1)
    rw [← hNdef] at he
    rw [he]
    exact hr1
  have hregF : ∀ x, (1 : K) ∈ M₁.idealOfIdealSheaf I₂ (M₁.stalkSubalgebra x) → IsRegularLocalRing (M₁.stalkSubalgebra x) := by
    intro x hx
    rw [hI₂ x] at hx
    have h1 := Desingularization.SemistableReduction.SchemeModels.Domination.one_mem_idealOfIdealSheaf_of_one_mem_pullback N hDDP hSS M₁ I₁ (hdom₁ x) hx
    rw [heq₁ x h1 (hNic _)]
    exact hregN _ h1
  obtain ⟨F, hFX, hFπ, hPU⟩ := hIFM K S₁ M₁ (M₁.idealOfIdealSheaf I₂) hic₁ hcohF hprF hregF
  have hsee := hE K F hPU htr
  obtain ⟨I, m, hIc, hmc, hnv1, hnv2, hIu, hmu, hreg2, hsnc2⟩ := hRNC K F hPU hsee
  have hFX' : F.X = _root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN := hFX.trans hX1
  have hlocM : ∀ x, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (M₁.stalkSubalgebra x) := fun x => (hB.1.mp (hSS K _ M₁ x)).1
  have hL1 : ∀ x₁, _root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks πN (M₁.stalkSubalgebra x₁) = π₀ (M₁.stalkSubalgebra x₁) := by
    intro x₁
    have hd0 := Desingularization.SemistableReduction.SchemeModels.Normalization.dominates_normalizationModel M₀ hNF (f₁ x₁)
    rw [← hNdef] at hd0
    rw [Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates N hDDP (hSS K _ M₁ x₁) (hdom₁ x₁) πN, hI₁ (f₁ x₁)]
    rw [hπ₀, pullback_eq_of_dominates hB hDDP hSS M₀ (M₀.idealOfIdealSheaf I₀) N hd0 (hlocM x₁) (hdom₁ x₁)]
  have hL2 : ∀ (R' : Subalgebra k K) (x₁ : S₁), Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' →
      _root_.Desingularization.LogRegularModels.Dominates R' (M₁.stalkSubalgebra x₁) → _root_.Desingularization.LogRegularModels.pullback F.X F.π R' = π₀ R' := by
    intro R' x₁ hl hd
    have hd0 := Desingularization.SemistableReduction.SchemeModels.Normalization.dominates_normalizationModel M₀ hNF (f₁ x₁)
    rw [← hNdef] at hd0
    have hd01 := Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans hd0 (hdom₁ x₁)
    rw [hFX, hFπ, Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates M₁ hDDP (hB.7 hl) hd (M₁.idealOfIdealSheaf I₂), hI₂ x₁, hL1 x₁]
    rw [hπ₀, pullback_eq_of_dominates hB hDDP hSS M₀ (M₀.idealOfIdealSheaf I₀) M₁ hd01 hl hd]
  have hchain : ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m,
      Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ x₁, _root_.Desingularization.LogRegularModels.Dominates R' (M₁.stalkSubalgebra x₁) := by
    intro R' hR'
    obtain ⟨hl, R₂, hR₂, hd2⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
    obtain ⟨-, R₁, hR₁, hd1⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR₂
    rw [hFX] at hR₁
    obtain ⟨x₁, rfl⟩ := hR₁
    exact ⟨hl, x₁, Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans hd1 hd2⟩
  have hIc' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN) I := hFX' ▸ hIc
  have hM1n' : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN) := hX1 ▸ hM1n
  have hpbc : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN) (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks πN) := by
    rw [← hX1]
    refine isCoherentIdeal_congr_aux ?_ hcohF
    rintro R ⟨x, rfl⟩
    exact hI₂ x
  obtain ⟨d₁, hd₁⟩ := hComp hW hπNc hIc'
  obtain ⟨-, heq1⟩ := hd₁ d₁ le_rfl
  set J₂ := _root_.Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN)
    (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks πN) d₁) I) with hJ₂
  have hQ₁c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks πN)
      (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks πN) d₁) I) :=
    (hI.12 ((hI.12 hpbc hpbc).2.2.1 d₁) hIc').1
  have hJ₂c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal N.spaceOfStalks J₂ := (hCE hW hM1n' hQ₁c).1
  have hmc' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂) m := by
    rw [heq1, ← hFX']
    exact hmc
  have hV2n : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂) := by
    rw [heq1, ← hFX']
    exact hnv1
  have hLO : Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂) N.spaceOfStalks := by
    unfold Desingularization.SemistableReduction.BirationalAlgebra.LiesOver
    intro R' hR'
    exact (isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR').2
  have hpb2c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂) (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks J₂) :=
    (hI.10 hW (isOpenIn_self hV hV2n) hLO hJ₂c).1
  obtain ⟨d₂, hd₂⟩ := hComp hW hJ₂c hmc'
  obtain ⟨-, heq2⟩ := hd₂ d₂ le_rfl
  set J₃ := _root_.Desingularization.LogRegularModels.extendByClosure (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂)
    (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks J₂) d₂) m) with hJ₃
  have hQ₂c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal (_root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₂)
      (Desingularization.SemistableReduction.BallPresentations.mulIdeal (Desingularization.SemistableReduction.BallPresentations.powIdeal (_root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks J₂) d₂) m) :=
    (hI.12 ((hI.12 hpb2c hpb2c).2.2.1 d₂) hmc').1
  have hJ₃c : _root_.Desingularization.LogRegularModels.IsCoherentIdeal N.spaceOfStalks J₃ := (hCE hW hV2n hQ₂c).1
  have hY : _root_.Desingularization.LogRegularModels.normalizedBlowup N.spaceOfStalks J₃ = _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.LogRegularModels.normalizedBlowup F.X I) m := by
    rw [heq2, heq1, hFX']
  have hunitN : ∀ R ∈ N.spaceOfStalks, (1 : K) ∈ π₀ R → (1 : K) ∈ πN R := by
    rintro R ⟨y, rfl⟩ h1
    rw [hI₁ y]
    exact h1
  have hJ₂u : ∀ R ∈ N.spaceOfStalks, (1 : K) ∈ πN R → (1 : K) ∈ J₂ R := by
    intro R hR h1
    apply one_mem_extendByClosure_aux
    intro R' hR' hle
    obtain ⟨hl, R0, hR0, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
    have hle0 := le_of_le_of_dominates hB hV hW hR hR0 hl hle hd
    have h10 : (1 : K) ∈ πN R0 := one_mem_of_le hI hW hπNc hR hR0 hle0 h1
    have hp : (1 : K) ∈ _root_.Desingularization.LogRegularModels.pullback N.spaceOfStalks πN R' := one_mem_pullback_aux hR0 hd h10
    refine one_mem_mulIdeal_powIdeal_aux d₁ hp ?_
    have hR'F : R' ∈ F.X := hFX' ▸ hR'
    apply hIu R' hR'F
    rw [hFX] at hR'F
    obtain ⟨x, rfl⟩ := hR'F
    rw [hFπ, hI₂ x]
    exact hp
  have hJ₃u : ∀ R ∈ N.spaceOfStalks, (1 : K) ∈ πN R → (1 : K) ∈ J₃ R := by
    intro R hR h1
    apply one_mem_extendByClosure_aux
    intro R' hR' hle
    obtain ⟨hl, R0, hR0, hd⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
    have hle0 := le_of_le_of_dominates hB hV hW hR hR0 hl hle hd
    have h10 : (1 : K) ∈ J₂ R0 := one_mem_of_le hI hW hJ₂c hR hR0 hle0 (hJ₂u R hR h1)
    refine one_mem_mulIdeal_powIdeal_aux d₂ (one_mem_pullback_aux hR0 hd h10) ?_
    have hR'2 : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup F.X I := by
      rw [hFX', ← heq1]
      exact hR'
    apply hmu R' hR'2
    obtain ⟨-, R1, hR1, hd1⟩ := isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'2
    have hR1' := hR1
    rw [hFX] at hR1'
    obtain ⟨x₁, rfl⟩ := hR1'
    refine one_mem_pullback_aux hR1 hd1 ?_
    rw [hFπ, hI₂ x₁]
    have hRn : N.stalkSubalgebra (f₁ x₁) ∈ N.spaceOfStalks := ⟨_, rfl⟩
    have hdn := Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans (hdom₁ x₁) hd1
    have hlen := le_of_le_of_dominates hB hV hW hR hRn hl hle hdn
    exact one_mem_pullback_aux hRn (hdom₁ x₁) (one_mem_of_le hI hW hπNc hR hRn hlen h1)
  refine ⟨J₃, hW, hJ₃c, ?_, ?_, ?_, ?_⟩
  · intro R' hR'
    rw [hY] at hR'
    exact hreg2 R' hR'
  · intro R' hR'
    rw [hY] at hR'
    obtain ⟨hl, x₁, hd⟩ := hchain R' hR'
    exact isRegularWithNormalCrossings_congr_aux (hL2 R' x₁ hl hd) (hsnc2 R' hR')
  · intro R' hR'
    rw [hY] at hR'
    obtain ⟨hl, x₁, hd⟩ := hchain R' hR'
    obtain ⟨g, hg⟩ := hprF x₁
    refine ⟨g, ?_⟩
    rw [← hL2 R' x₁ hl hd, hFX, hFπ,
      Desingularization.SemistableReduction.SchemeModels.Domination.pullback_eq_spanIn_of_dominates M₁ hDDP (hB.7 hl) hd (M₁.idealOfIdealSheaf I₂), hg,
      spanIn_spanIn_singleton_aux hd.1]
  · intro R hR h1
    exact hJ₃u R hR (hunitN R hR h1)

end Desingularization.SemistableReduction.RegularSncBlowups
