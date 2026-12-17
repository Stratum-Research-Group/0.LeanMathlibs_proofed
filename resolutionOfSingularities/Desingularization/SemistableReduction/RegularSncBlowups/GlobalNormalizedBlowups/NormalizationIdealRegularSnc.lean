import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FamilyLocalUniformization.ComponentBlowups.NormalizationIdealConditions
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
import Desingularization.SemistableReduction.SchemeModels.DominationPredicates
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

namespace GlobalNormalizedBlowups
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R' : Subalgebra k K} (h : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' ∧ ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates R' R := by
  obtain ⟨R, hR, j, -, -, A, -, hR'A, hdom⟩ := h
  exact ⟨(hB.spec_iff.1 hR'A).1, R, hR, hdom⟩

theorem isOpenIn_self (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) : _root_.Desingularization.LogRegularModels.IsOpenSubspace W W := by
  exact ⟨fun _ h => h, fun R hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {R R₁ R' : Subalgebra k K}
    (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hl : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (hle : R ≤ R') (hd : _root_.Desingularization.LogRegularModels.Dominates R' R₁) : R ≤ R₁ := by
  obtain ⟨R₂, ⟨hR₂, hdom₂⟩, -⟩ := hB.centre hl hle
  obtain ⟨hR₂W, hRR₂⟩ := (hV.gen hW hR).1 hR₂
  have hEq : R₂ = R₁ := hV.dom_eq hW hR₂W hR₁ hl hdom₂ hd
  exact hEq ▸ hRR₂

theorem one_mem_of_le (hI : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k) {W : _root_.Desingularization.LogRegularModels.Model k K} (hW : _root_.Desingularization.LogRegularModels.IsNormalVariety W) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J)
    {R R₁ : Subalgebra k K} (hR : R ∈ W) (hR₁ : R₁ ∈ W) (hle : R ≤ R₁) (h1 : (1 : K) ∈ J R) :
    (1 : K) ∈ J R₁ := by
  rw [hI.gen hW hJ hR hR₁ hle]
  exact Submodule.subset_span h1

theorem one_mem_span_pow {R : Subalgebra k K} {T : Set K} (h : (1 : K) ∈ T) (d : ℕ) :
    (1 : K) ∈ ((Submodule.span R T ^ d : Submodule R K) : Set K) := by
  have h1 : (1 : K) ∈ Submodule.span R T := Submodule.subset_span h
  simpa using Submodule.pow_mem_pow (Submodule.span R T) h1 d

theorem one_mem_spanIn_products {R : Subalgebra k K} {T T' : Set K} (h : (1 : K) ∈ T) (h' : (1 : K) ∈ T') :
    (1 : K) ∈ _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ T, ∃ b ∈ T', f = a * b} := by
  exact Submodule.subset_span ⟨1, h, 1, h', (mul_one 1).symm⟩

theorem pullback_eq_of_dominates (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hDU : Desingularization.SemistableReduction.SchemeModels.DominationDeterminesPoint k) (hPL : Desingularization.SemistableReduction.SchemeModels.StalkSubalgebraMemSpecSelf k) {X₀ S' : Scheme.{u}} [IsIntegral X₀]
    [IsIntegral S'] (M₀ : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel X₀ k K) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (M' : Desingularization.SemistableReduction.SchemeModels.FunctionFieldModel S' k K) {x' : S'} {x0 : X₀}
    (hd0 : _root_.Desingularization.LogRegularModels.Dominates (M'.stalkSubalgebra x') (M₀.stalkSubalgebra x0)) {O : Subalgebra k K} (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra O) (hd : _root_.Desingularization.LogRegularModels.Dominates O (M'.stalkSubalgebra x')) :
    _root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks J O = _root_.Desingularization.LogRegularModels.spanIn O (_root_.Desingularization.LogRegularModels.pullback M₀.spaceOfStalks J (M'.stalkSubalgebra x')) := by
  have key : ∀ {O' : Subalgebra k K}, O' ∈ _root_.Desingularization.LogRegularModels.spec O' →
      _root_.Desingularization.LogRegularModels.Dominates O' (M₀.stalkSubalgebra x0) →
      {f | ∃ R ∈ M₀.spaceOfStalks, _root_.Desingularization.LogRegularModels.Dominates O' R ∧ f ∈ J R} =
        J (M₀.stalkSubalgebra x0) := by
    intro O' hO' hd'
    ext f
    constructor
    · rintro ⟨R, ⟨y, rfl⟩, hdy, hf⟩
      have hy : y = x0 := hDU K X₀ M₀ O' y x0 hO' hdy hd'
      subst hy
      exact hf
    · intro hf
      exact ⟨_, ⟨x0, rfl⟩, hd', hf⟩
  have hOd : _root_.Desingularization.LogRegularModels.Dominates O (M₀.stalkSubalgebra x0) :=
    Desingularization.SemistableReduction.SchemeModels.Domination.dominates_trans hd0 hd
  unfold _root_.Desingularization.LogRegularModels.pullback
  rw [key (hB.self hO) hOd, key (hPL K S' M' x') hd0,
    Desingularization.SemistableReduction.SchemeModels.Domination.spanIn_spanIn hd.1]

end GlobalNormalizedBlowups

private theorem isCoherentIdeal_congr_on {k K : Type u} [Field k] [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K}
    {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J' := by
  intro A hA hAW
  obtain ⟨S, hS, hSA, hne, hspan⟩ := hJ A hA hAW
  exact ⟨S, hS, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hspan R hR)⟩

private theorem pullback_congr_on {k K : Type u} [Field k] [Field K] [Algebra k K] {W : _root_.Desingularization.LogRegularModels.Model k K}
    {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) :
    _root_.Desingularization.LogRegularModels.pullback W J = _root_.Desingularization.LogRegularModels.pullback W J' := by
  funext R'
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rw [← h R hR]; exact hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, by rw [h R hR]; exact hf⟩

private theorem isCoherentIdeal_mulIdeal_powIdeal {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K} {J J' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J) (hJ' : _root_.Desingularization.LogRegularModels.IsCoherentIdeal W J') (d : ℕ) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal W (mulIdeal (powIdeal J d) J') := by
  open scoped Pointwise in
  · have hfin : ∀ {S : Set K}, S.Finite → ∀ n : ℕ, (S ^ n).Finite := by
      intro S hS n
      induction n with
      | zero =>
        rw [pow_zero]
        exact Set.finite_one
      | succ n ih =>
        rw [pow_succ]
        exact Set.Finite.mul ih hS
    have hsub : ∀ {A : Subalgebra k K} {S : Set K}, S ⊆ (A : Set K) → ∀ n : ℕ, S ^ n ⊆ (A : Set K) := by
      intro A S hS n
      induction n with
      | zero =>
        rw [pow_zero, Set.one_subset]
        exact A.one_mem
      | succ n ih =>
        rw [pow_succ]
        rintro x ⟨a, ha, b, hb, rfl⟩
        exact A.mul_mem (ih ha) (hS hb)
    intro A hA hAW
    obtain ⟨S, hSf, hSA, ⟨s, hsS, hs0⟩, hS⟩ := hJ A hA hAW
    obtain ⟨S', hSf', hSA', ⟨s', hsS', hs0'⟩, hS'⟩ := hJ' A hA hAW
    refine ⟨S ^ d * S', Set.Finite.mul (hfin (show S.Finite from hSf) d) (show S'.Finite from hSf'), ?_,
      ⟨s ^ d * s', Set.mul_mem_mul (Set.pow_mem_pow hsS) hsS', mul_ne_zero (pow_ne_zero _ hs0) hs0'⟩, ?_⟩
    · rintro x ⟨a, ha, b, hb, rfl⟩
      exact A.mul_mem (hsub hSA d ha) (hSA' hb)
    · intro R hR
      have hpow : powIdeal J d R = ((Submodule.span R (S ^ d) : Submodule R K) : Set K) := by
        show ((Submodule.span R (J R) ^ d : Submodule R K) : Set K) = _
        rw [hS R hR]
        unfold _root_.Desingularization.LogRegularModels.spanIn
        rw [Submodule.span_eq, Submodule.span_pow]
      have hset : {f | ∃ a ∈ powIdeal J d R, ∃ b ∈ J' R, f = a * b} =
          ((Submodule.span R (S ^ d) : Submodule R K) : Set K) * ((Submodule.span R S' : Submodule R K) : Set K) := by
        rw [hpow, hS' R hR]
        ext f
        simp only [Set.mem_ofPred_eq, Set.mem_mul, _root_.Desingularization.LogRegularModels.spanIn]
        constructor
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨a, ha, b, hb, rfl⟩
        · rintro ⟨a, ha, b, hb, rfl⟩
          exact ⟨a, ha, b, hb, rfl⟩
      show _root_.Desingularization.LogRegularModels.spanIn R {f | ∃ a ∈ powIdeal J d R, ∃ b ∈ J' R, f = a * b} = _root_.Desingularization.LogRegularModels.spanIn R (S ^ d * S')
      rw [hset]
      unfold _root_.Desingularization.LogRegularModels.spanIn
      rw [← Submodule.mul_eq_span_mul_set, Submodule.span_mul_span]

private theorem isCoherentIdeal_pullback_of_model {k K : Type u} [Field k] [Field K] [Algebra k K]
    (hB : SubalgebraSpectrumProperties k) {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S']
    (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (f : S' ⟶ S) (hc : IsCompatible M M' f)
    (hV : _root_.Desingularization.LogRegularModels.IsNormalVariety M.spaceOfStalks) (hV' : _root_.Desingularization.LogRegularModels.IsNormalVariety M'.spaceOfStalks)
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal M.spaceOfStalks J) :
    _root_.Desingularization.LogRegularModels.IsCoherentIdeal M'.spaceOfStalks (_root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J) := by
  obtain ⟨I, hI0, hIJ⟩ := idealSheafOfCoherentIdeal k K S M J hV hJ
  obtain ⟨I', hI'0, hI'⟩ := existsIdealSheafOfPullback k K S S' M M' f I hI0 hc
  have hcoh := idealOfIdealSheafCoherent k hB K S' M' I' hI'0 hV'
  have hpb : _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks (M.idealOfIdealSheaf I) = _root_.Desingularization.LogRegularModels.pullback M.spaceOfStalks J :=
    pullback_congr_on (by rintro R ⟨x, rfl⟩; exact hIJ x)
  refine isCoherentIdeal_congr_on ?_ hcoh
  rintro R ⟨x', rfl⟩
  rw [hI' x', hpb]

open GlobalNormalizedBlowups in
theorem existsNormalizationIdealRegularSnc_of_localRefinement (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hE : Desingularization.SemistableReduction.SchemeModels.InitialFrameTrivialChainProperty k n) (hTR : Desingularization.SemistableReduction.BallPresentations.ToricResolution k) :
    Desingularization.SemistableReduction.RegularSncBlowups.ExistsNormalizationIdealRegularSnc k n := by
  open Desingularization.LogRegularModels Desingularization.SemistableReduction.SchemeModels.Domination in
  · classical
    intro K _ _ X₀ _ _ M₀ hNF I₀ htr hreg
    have hB : SubalgebraSpectrumProperties k := subalgebraSpectrumProperties k
    have hV : NormalVarietyProperties k := ChartProperties.normalVarietyProperties k
    have hI : CoherentIdealProperties k := ChartProperties.idealSheafAxioms k
    have hDU : DominationDeterminesPoint k := dominationDeterminesPoint k
    have hPL : StalkSubalgebraMemSpecSelf k := isLocalRing_stalkSubalgebra k
    have hCC : CompatibilityClosedUnderComp k := compatible_under_composition k
    have hIVS : IsVarietySpaceOfIntegrallyClosed k :=
      isVarietySpaceOfIntegrallyClosed_of_subalgebraSpectrumProperties k hB
    have hNic : ∀ x, IsIntegrallyClosed ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x) :=
      Normalization.isIntegrallyClosed_stalkSubalgebra_normalizationModel M₀ hNF
    have hNd : ∀ x, _root_.Desingularization.LogRegularModels.Dominates
        ((Normalization.normalizationModel M₀ hNF).stalkSubalgebra x)
        (M₀.stalkSubalgebra (Normalization.fromNormalization X₀ x)) :=
      Normalization.dominates_normalizationModel M₀ hNF
    have hNeqic := Normalization.stalkSubalgebra_normalizationModel_eq_of_isIntegrallyClosed M₀ hNF
    have hc₁ : IsCompatible M₀ (Normalization.normalizationModel M₀ hNF) (Normalization.fromNormalization X₀) :=
      fun x' a => Normalization.normalizationFunctionFieldToField_stalkMap M₀ x' a
    have hI₀ : I₀ ≠ ⊥ := by
      intro h
      have hgen : genericPoint X₀ ∈ I₀.support := by
        rw [h, Scheme.IdealSheafData.support_bot]
        trivial
      exact (hreg _).1 hgen (show IsRegularLocalRing X₀.functionField from inferInstance)
    generalize Normalization.normalizationModel M₀ hNF = N at hNic hNd hNeqic hc₁ ⊢
    have hX₁n : IsNormalVariety N.spaceOfStalks := hIVS K _ N hNic
    obtain ⟨I₁, hI₁0, hI₁⟩ := existsIdealSheafOfPullback k K X₀ _ M₀ N _ I₀ hI₀ hc₁
    have hJ₁coh : IsCoherentIdeal N.spaceOfStalks (N.idealOfIdealSheaf I₁) :=
      idealOfIdealSheafCoherent k hB K _ N I₁ hI₁0 hX₁n
    have key : ∀ {O : Subalgebra k K} (x' : Normalization.normalization X₀), IsLocalSubalgebra O →
        _root_.Desingularization.LogRegularModels.Dominates O (N.stalkSubalgebra x') →
        pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) O = pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁) O := by
      intro O x' hO hd
      rw [pullback_eq_spanIn_of_dominates N hDU (hB.self hO) hd, hI₁ x']
      exact GlobalNormalizedBlowups.pullback_eq_of_dominates hB hDU hPL M₀ _ N (hNd x') hO hd
    obtain ⟨S₂, _, M₂, f₂, -, hc₂, -, hM₂sp, hd₂, hic₂, hpr₂, heq₂⟩ :=
      exists_normalizedBlowup_model (existsBlowupModelIsoOffCenter k hDU hPL) (existsNormalizationModelIsoOverNormalLocus k hNF)
        hCC hPL hDU N I₁ hI₁0 ⊥ (fun x hx => absurd hx (by simp))
    have hX₂eq : M₂.spaceOfStalks = normalizedBlowup N.spaceOfStalks (N.idealOfIdealSheaf I₁) := by
      rw [hM₂sp]
      refine (normalizedBlowup_eq_normalizationBlowup k K N.spaceOfStalks _ ?_ ?_).symm
      · rintro R ⟨x, rfl⟩
        exact hPL K _ N x
      · intro R hR
        have h := hI.at_pt (GlobalNormalizedBlowups.isOpenIn_self hV hX₁n) hJ₁coh hR
        exact ⟨_, h.1, h.2.1.symm⟩
    have hM₂loc : ∀ x₂, IsLocalSubalgebra (M₂.stalkSubalgebra x₂) := fun x₂ => (hB.spec_iff.1 (hPL K _ M₂ x₂)).1
    have hX₂n : IsNormalVariety M₂.spaceOfStalks := hIVS K _ M₂ hic₂
    have hπ₂ : ∀ x₂, pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₂.stalkSubalgebra x₂) =
        pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁) (M₂.stalkSubalgebra x₂) := fun x₂ =>
      key (f₂ x₂) (hM₂loc x₂) (hd₂ x₂)
    have hcoh₂ : IsCoherentIdeal M₂.spaceOfStalks (pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) := by
      refine isCoherentIdeal_congr_on ?_ (isCoherentIdeal_pullback_of_model hB N M₂ f₂ hc₂ hX₁n hX₂n hJ₁coh)
      rintro R ⟨x₂, rfl⟩
      exact (hπ₂ x₂).symm
    have hprin₂ : ∀ x₂, IsPrincipalAt (pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) (M₂.stalkSubalgebra x₂) := by
      intro x₂
      obtain ⟨g, hg⟩ := hpr₂ x₂
      exact ⟨g, (hπ₂ x₂).trans hg⟩
    have hreg₂ : ∀ x₂, (1 : K) ∈ pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₂.stalkSubalgebra x₂) →
        IsRegularLocalRing (M₂.stalkSubalgebra x₂) := by
      intro x₂ h1
      have hdom0 := SchemeModels.Domination.dominates_trans (hNd (f₂ x₂)) (hd₂ x₂)
      have h1' := one_mem_idealOfIdealSheaf_of_one_mem_pullback M₀ hDU hPL M₂ I₀ hdom0 h1
      have hns := notMemSupportOfOneMemIdeal k K X₀ M₀ I₀ _ h1'
      have hregs : IsRegularLocalRing (X₀.presheaf.stalk (Normalization.fromNormalization X₀ (f₂ x₂))) := by
        by_contra hc
        exact hns ((hreg _).2 hc)
      have hregM := ((stalkRegularIntegrallyClosedIff k K X₀ M₀ _).1).1 hregs
      have hicM := isIntegrallyClosed_of_isRegular k K X₀ M₀ _ hregM
      have hNeq := hNeqic (f₂ x₂) hicM
      have h1N : (1 : K) ∈ N.idealOfIdealSheaf I₁ (N.stalkSubalgebra (f₂ x₂)) := by
        rw [hI₁]
        exact one_mem_pullback_of_one_mem M₀ N _ (hNd (f₂ x₂)) h1'
      rw [heq₂ x₂ h1N (hNic _), hNeq]
      exact hregM
    obtain ⟨F, hFX, hFπ, hPU⟩ := existsInitialFrameOfModel k hIVS
      (goodOfRegularUnitIdeal_of_sncIffRegularParameters k (LogCharts.LogChartProperties.sncIffRegularParameters k))
      K S₂ M₂ _ hic₂ hcoh₂ hprin₂ hreg₂
    have hSee := hE K F hPU htr
    obtain ⟨I, m, hIc, hmc, hX₃n, hZn, hIu, hmu, hZreg, hZsnc⟩ :=
      regularNormalCrossingsModelOfInitialFrame k (ChartProperties.normalizedBlowupIsVariety k) hTR (existsValuationCenter k)
        (regularOfStrictNormalCrossings_of_sncIffRegularParameters k (LogCharts.LogChartProperties.sncIffRegularParameters k))
        K F hPU hSee
    rw [hFX] at hIc hmc hX₃n hZn hIu hmu hZreg hZsnc
    rw [hFπ] at hIu hmu hZsnc
    have hcomp : NormalizedBlowupComp k := ChartProperties.normalizedBlowupComp k
    have hCE : ClosureExtensionProperties k := ChartProperties.closureExtensionProperties k
    have hdom0 : ∀ x₂, Dominates (M₂.stalkSubalgebra x₂) (M₀.stalkSubalgebra (Normalization.fromNormalization X₀ (f₂ x₂))) :=
      fun x₂ => SchemeModels.Domination.dominates_trans (hNd (f₂ x₂)) (hd₂ x₂)
    
    have hIc' : IsCoherentIdeal (normalizedBlowup N.spaceOfStalks (N.idealOfIdealSheaf I₁)) I := hX₂eq ▸ hIc
    obtain ⟨d₁, hd₁⟩ := hcomp hX₁n hJ₁coh hIc'
    obtain ⟨-, hnbl₁⟩ := hd₁ d₁ le_rfl
    have hpb₁coh : IsCoherentIdeal M₂.spaceOfStalks (pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁)) :=
      isCoherentIdeal_pullback_of_model hB N M₂ f₂ hc₂ hX₁n hX₂n hJ₁coh
    have hL₁coh : IsCoherentIdeal (normalizedBlowup N.spaceOfStalks (N.idealOfIdealSheaf I₁))
        (mulIdeal (powIdeal (pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁)) d₁) I) := by
      rw [← hX₂eq]
      exact isCoherentIdeal_mulIdeal_powIdeal hpb₁coh hIc d₁
    have hJ₂coh := (hCE hX₁n (hX₂eq ▸ hX₂n) hL₁coh).1
    generalize hJ₂ : extendByClosure (normalizedBlowup N.spaceOfStalks (N.idealOfIdealSheaf I₁))
        (mulIdeal (powIdeal (pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁)) d₁) I) = J₂ at hJ₂coh hnbl₁
    have hX₃eq : normalizedBlowup N.spaceOfStalks J₂ = normalizedBlowup M₂.spaceOfStalks I := by
      rw [hnbl₁, hX₂eq]
    
    obtain ⟨S₃, _, M₃, f₃, -, hc₃, -, hM₃sp, -, hic₃⟩ :=
      exists_normalizedBlowup_model_of_isCoherentIdeal (existsBlowupModelIsoOffCenter k hDU hPL)
        (existsNormalizationModelIsoOverNormalLocus k hNF) hCC hPL hDU (normalizedBlowup_eq_normalizationBlowup k)
        (idealSheafOfCoherentIdeal k) N hX₁n hNic J₂ hJ₂coh ⊥ (fun x hx => absurd hx (by simp))
    have hpb₂coh : IsCoherentIdeal (normalizedBlowup N.spaceOfStalks J₂) (pullback N.spaceOfStalks J₂) := by
      rw [← hM₃sp]
      exact isCoherentIdeal_pullback_of_model hB N M₃ f₃ hc₃ hX₁n (hIVS K _ M₃ hic₃) hJ₂coh
    have hmc' : IsCoherentIdeal (normalizedBlowup N.spaceOfStalks J₂) m := hX₃eq ▸ hmc
    obtain ⟨d₂, hd₂'⟩ := hcomp hX₁n hJ₂coh hmc'
    obtain ⟨-, hnbl₂⟩ := hd₂' d₂ le_rfl
    have hL₂coh : IsCoherentIdeal (normalizedBlowup N.spaceOfStalks J₂)
        (mulIdeal (powIdeal (pullback N.spaceOfStalks J₂) d₂) m) :=
      isCoherentIdeal_mulIdeal_powIdeal hpb₂coh hmc' d₂
    have hJ₃coh := (hCE hX₁n (hX₃eq ▸ hX₃n) hL₂coh).1
    have hZ : normalizedBlowup N.spaceOfStalks
        (extendByClosure (normalizedBlowup N.spaceOfStalks J₂) (mulIdeal (powIdeal (pullback N.spaceOfStalks J₂) d₂) m)) =
        normalizedBlowup (normalizedBlowup M₂.spaceOfStalks I) m := by
      rw [hnbl₂, hX₃eq]
    
    have hfin : ∀ R ∈ normalizedBlowup (normalizedBlowup M₂.spaceOfStalks I) m, IsLocalSubalgebra R ∧
        ∃ x₂, Dominates R (M₂.stalkSubalgebra x₂) := by
      intro R hR
      obtain ⟨hRloc, R₃, hR₃, hdR₃⟩ := GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR
      obtain ⟨-, R₂, ⟨x₂, rfl⟩, hdR₂⟩ := GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR₃
      exact ⟨hRloc, x₂, SchemeModels.Domination.dominates_trans hdR₂ hdR₃⟩
    have hπR : ∀ {R : Subalgebra k K} (x₂ : S₂), IsLocalSubalgebra R → Dominates R (M₂.stalkSubalgebra x₂) →
        pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R =
          spanIn R (pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₂.stalkSubalgebra x₂)) :=
      fun x₂ hR hd => GlobalNormalizedBlowups.pullback_eq_of_dominates hB hDU hPL M₀ _ M₂ (hdom0 x₂) hR hd
    refine ⟨_, hX₁n, hJ₃coh, ?_, ?_, ?_, ?_⟩
    · intro R hR
      rw [hZ] at hR
      exact hZreg R hR
    · intro R hR
      rw [hZ] at hR
      have h := hZsnc R hR
      obtain ⟨hRloc, x₂, hd⟩ := hfin R hR
      have heqR : pullback M₂.spaceOfStalks (pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀)) R =
          pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) R := by
        rw [pullback_eq_spanIn_of_dominates M₂ hDU (hB.self hRloc) hd, hπR x₂ hRloc hd]
      unfold IsRegularWithNormalCrossings at h ⊢
      rw [heqR] at h
      exact h
    · intro R hR
      rw [hZ] at hR
      obtain ⟨hRloc, x₂, hd⟩ := hfin R hR
      obtain ⟨g, hg⟩ := hprin₂ x₂
      refine ⟨g, ?_⟩
      rw [hπR x₂ hRloc hd, hg, SchemeModels.Domination.spanIn_spanIn hd.1]
    · rintro R ⟨x₁, rfl⟩ h1
      have h1J₁ : (1 : K) ∈ N.idealOfIdealSheaf I₁ (N.stalkSubalgebra x₁) := by
        rw [hI₁]
        exact h1
      have up : ∀ {J : Desingularization.LogRegularModels.IdealSheaf k K}, IsCoherentIdeal N.spaceOfStalks J →
          (1 : K) ∈ J (N.stalkSubalgebra x₁) → ∀ {O R₁ : Subalgebra k K}, IsLocalSubalgebra O →
          N.stalkSubalgebra x₁ ≤ O → R₁ ∈ N.spaceOfStalks → Dominates O R₁ → (1 : K) ∈ J R₁ := by
        intro J hJ h1 O R₁ hO hle hR₁ hd
        exact GlobalNormalizedBlowups.one_mem_of_le hI hX₁n hJ ⟨x₁, rfl⟩ hR₁
          (GlobalNormalizedBlowups.le_of_le_of_dominates hB hV hX₁n ⟨x₁, rfl⟩ hR₁ hO hle hd) h1
      
      have h1J₂ : (1 : K) ∈ J₂ (N.stalkSubalgebra x₁) := by
        rw [← hJ₂]
        refine ⟨Subalgebra.one_mem _, fun R' hR' hle => ?_⟩
        obtain ⟨hR'loc, R₁, hR₁, hd'⟩ := GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
        have hp : (1 : K) ∈ pullback N.spaceOfStalks (N.idealOfIdealSheaf I₁) R' :=
          Submodule.subset_span ⟨R₁, hR₁, hd', up hJ₁coh h1J₁ hR'loc hle hR₁ hd'⟩
        have hR'₂ : R' ∈ M₂.spaceOfStalks := by
          rw [hX₂eq]
          exact hR'
        obtain ⟨x₂, rfl⟩ := hR'₂
        have hIR' : (1 : K) ∈ I (M₂.stalkSubalgebra x₂) := hIu _ ⟨x₂, rfl⟩ (by rw [hπ₂ x₂]; exact hp)
        exact GlobalNormalizedBlowups.one_mem_spanIn_products (GlobalNormalizedBlowups.one_mem_span_pow hp d₁) hIR'
      refine ⟨Subalgebra.one_mem _, fun R' hR' hle => ?_⟩
      obtain ⟨hR'loc, R₁, hR₁, hd'⟩ := GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'
      have hp : (1 : K) ∈ pullback N.spaceOfStalks J₂ R' :=
        Submodule.subset_span ⟨R₁, hR₁, hd', up hJ₂coh h1J₂ hR'loc hle hR₁ hd'⟩
      have hR'₃ : R' ∈ normalizedBlowup M₂.spaceOfStalks I := by
        rw [← hX₃eq]
        exact hR'
      obtain ⟨-, R₂, ⟨x₂, rfl⟩, hd₂R'⟩ := GlobalNormalizedBlowups.isLocalSubalgebra_and_dominates_of_mem_normalizedBlowup hB hR'₃
      have hdR'N := SchemeModels.Domination.dominates_trans (hd₂ x₂) hd₂R'
      have h1N : (1 : K) ∈ N.idealOfIdealSheaf I₁ (N.stalkSubalgebra (f₂ x₂)) :=
        up hJ₁coh h1J₁ hR'loc hle ⟨f₂ x₂, rfl⟩ hdR'N
      have hpx₂ : (1 : K) ∈ pullback M₀.spaceOfStalks (M₀.idealOfIdealSheaf I₀) (M₂.stalkSubalgebra x₂) := by
        rw [hπ₂ x₂]
        exact Submodule.subset_span ⟨_, ⟨f₂ x₂, rfl⟩, hd₂ x₂, h1N⟩
      have hmR' : (1 : K) ∈ m R' :=
        hmu R' hR'₃ (Submodule.subset_span ⟨_, ⟨x₂, rfl⟩, hd₂R', hpx₂⟩)
      exact GlobalNormalizedBlowups.one_mem_spanIn_products (GlobalNormalizedBlowups.one_mem_span_pow hp d₂) hmR'

end Desingularization.SemistableReduction.RegularSncBlowups
