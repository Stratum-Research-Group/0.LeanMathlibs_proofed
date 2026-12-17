import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.Domination.CommonResidue
import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.Domination
import Desingularization.WeakFactorization.SchemeModels.RegularBlowups
import Desingularization.SemistableReduction.FunctionFieldModels.CenterOfTrivialGrading
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.NormalizedBlowupResolution.ChartIdealBoundsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ComponentDecompositionSupplement
import Desingularization.SemistableReduction.ComponentBlowups.ConductorSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationGeneratorsSupplement
import Desingularization.SemistableReduction.ComponentBlowups.NormalizationIdealConditionsSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra Domination

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def ChartDivisibility : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π II C : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ρ₀ : ℕ),
  ResidualPrincipalInput X π II ρ₀ → GoodCenter X π II ρ₀ C → ∀ z ∈ X, (1 : K) ∉ C z → ∀ (P : LogMonomialPresentation π II z) (i : Fin P.coordinates.r),
  C z = _root_.Desingularization.LogRegularModels.spanIn z (insert ((P.coordinates.e i : Kˣ) : K) ((fun j => P.coordinates.y (P.unit j)) '' hullIndices P)) →
  ∀ z' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, _root_.Desingularization.LogRegularModels.Dominates z' z → InNonMonomialLocus (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π C)) (_root_.Desingularization.LogRegularModels.pullback X II) ρ₀ z' →
    ((P.coordinates.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z' ∧ (∀ f ∈ C z, f / ((P.coordinates.e i : Kˣ) : K) ∈ z') ∧
      ∀ j ∈ hullIndices P, P.coordinates.y (P.unit j) / ((P.coordinates.e i : Kˣ) : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits z'

private theorem mem_spec_adjoin_div_of_chart {K : Type u} [Field K] [Algebra k K]
    {z z' : Subalgebra k K} {Cz : Set K} {e j : K}
    (hzreg : IsRegularLocalRing ↥z) (hCsub : Cz ⊆ ↑z) (hspan : _root_.Desingularization.LogRegularModels.spanIn z Cz = Cz)
    (hprime : (Ideal.span {y : ↥z | ↑y ∈ Cz}).IsPrime)
    (hquot : IsRegularLocalRing (↥z ⧸ Ideal.span {y : ↥z | ↑y ∈ Cz}))
    (hzsff : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField z)
    (he : e ∈ Cz) (he0 : e ≠ 0) (hj : j ∈ Cz) (hj0 : j ≠ 0)
    (hloc : IsLocalSubalgebra z') (hdom : _root_.Desingularization.LogRegularModels.Dominates z' z)
    (hdiv : ∀ f ∈ Cz, f / e ∈ z')
    (hz' : z' ∈ _root_.Desingularization.LogRegularModels.spec
      (_root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑z ∪ (fun f => f / j) '' Cz)))) :
    Algebra.adjoin k (↑z ∪ (fun f => f / e) '' Cz) ≤ z' ∧
      z' ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k (↑z ∪ (fun f => f / e) '' Cz)) := by
  classical
  have ssp := _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have key : ∀ {R : Subalgebra k K} {x : K}, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x :=
    Iff.rfl
  obtain ⟨hzz', hnz'⟩ := hdom
  have hzB : z ≤ Algebra.adjoin k (↑z ∪ (fun f => f / e) '' Cz) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hB : Algebra.adjoin k (↑z ∪ (fun f => f / e) '' Cz) ≤ z' := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hzz' hx
    · exact hdiv f hf
  refine ⟨hB, ?_⟩
  obtain ⟨T, ⟨hTspec, hTdom⟩, -⟩ := ssp.centre hloc hB
  obtain ⟨p, hp, hTeq⟩ := id hTspec
  obtain ⟨hTz', hnT⟩ := hTdom
  have hBT : Algebra.adjoin k (↑z ∪ (fun f => f / e) '' Cz) ≤ T := by
    rw [hTeq]
    exact _root_.Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.le_localizationAt _ p
  have hTloc : IsLocalSubalgebra T := (ssp.spec_iff.1 hTspec).1
  have hTz : _root_.Desingularization.LogRegularModels.Dominates T z := by
    refine (⟨hzB.trans hBT, ?_⟩ : z ≤ T ∧ _root_.Desingularization.LogRegularModels.nonUnits z ⊆ _root_.Desingularization.LogRegularModels.nonUnits T)
    intro x hx
    obtain ⟨hxz, hxu⟩ := key.1 hx
    refine key.2 ⟨hzB.trans hBT hxz, fun hu => ?_⟩
    exact (key.1 (hnz' hx)).2 (Domination.isUnitIn_of_le hTz' hu)
  have hTreg : IsRegularLocalRing ↥T :=
    _root_.Desingularization.WeakFactorization.SchemeModels.regular_of_blowup_regular_center
      z T Cz e hzreg hCsub hspan hprime hquot he he0 hTspec hTz
  have := hTreg
  have hic : IsIntegrallyClosed ↥T :=
    _root_.Desingularization.SemistableReduction.SchemeModels.IntegrallyClosedOfRegular.isIntegrallyClosed_of_isRegularLocalRing ↥T
  have hTsff : _root_.Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField T := by
    intro x
    obtain ⟨a, ha, b, hb, hb0, hx⟩ := hzsff x
    exact ⟨a, hzB.trans hBT ha, b, hzB.trans hBT hb, hb0, hx⟩
  have hTcl : ∀ w : K, IsIntegral ↥T w → w ∈ T :=
    _root_.Desingularization.SemistableReduction.SchemeModels.Normalization.mem_of_isIntegral_of_isIntegrallyClosed hTsff hic
  have unitT : ∀ w ∈ T, _root_.Desingularization.LogRegularModels.IsUnitIn z' w → _root_.Desingularization.LogRegularModels.IsUnitIn T w := by
    intro w hw hu
    by_contra h
    exact (key.1 (hnT (key.2 ⟨hw, h⟩))).2 hu
  obtain ⟨p', hp', hz'eq⟩ := id hz'
  have hAz' : _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑z ∪ (fun f => f / j) '' Cz)) ≤ z' := by
    rw [hz'eq]
    exact _root_.Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.le_localizationAt _ p'
  have hej : e / j ∈ z' :=
    hAz' (_root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _
      (Algebra.subset_adjoin (Or.inr ⟨e, he, rfl⟩)))
  have hje : j / e ∈ T := hBT (Algebra.subset_adjoin (Or.inr ⟨j, hj, rfl⟩))
  have hjeU : _root_.Desingularization.LogRegularModels.IsUnitIn T (j / e) := by
    refine unitT _ hje ?_
    have h3 : (j / e)⁻¹ ∈ z' := by rw [inv_div]; exact hej
    exact (⟨hdiv j hj, div_ne_zero hj0 he0, h3⟩ : j / e ∈ z' ∧ j / e ≠ 0 ∧ (j / e)⁻¹ ∈ z')
  obtain ⟨-, -, hjeinv⟩ := hjeU
  have hBjT : Algebra.adjoin k (↑z ∪ (fun f => f / j) '' Cz) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨f, hf, rfl⟩)
    · exact hzB.trans hBT hx
    · have hfe : f / e ∈ T := hBT (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩))
      have heq : f / j = f / e * (j / e)⁻¹ := by
        field_simp
      show f / j ∈ T
      rw [heq]
      exact T.mul_mem hfe hjeinv
  have hAT : _root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑z ∪ (fun f => f / j) '' Cz)) ≤ T :=
    _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le
      hBjT hTcl
  have hz'T : z' ≤ T := by
    rw [hz'eq]
    refine _root_.Desingularization.WeakFactorization.SchemeModels.RegularBlowupDomination.localizationAt_le_of_isUnitIn
      hp' hAT ?_
    intro y hy
    refine unitT _ (hAT y.2) ?_
    have hyu := _root_.Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.isUnitIn_localizationAt hy
    rw [← hz'eq] at hyu
    exact hyu
  have hz'eqT : z' = T := le_antisymm hz'T hTz'
  rw [hz'eqT]
  exact hTspec

theorem generic_point_over_center_unique_of_chart_divisibility (hP : PermissibleBlowup k) (hcg : ChartDivisibility k) : GenericPointOverCenterUnique k := by
  classical
  intro K _ _ X π II C ρ₀ hin hC z hzX hzgen h1 z₁ hz₁ z₂ hz₂ hd₁ hd₂
  have ssp := _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have nvp := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have key : ∀ {R : Subalgebra k K} {x : K}, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R ↔ x ∈ R ∧ ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R x :=
    Iff.rfl
  obtain ⟨⟨hX, -, hLM, -⟩, -⟩ := id hin
  obtain ⟨⟨⟨-, hreg⟩, -⟩, -, hgood⟩ := id hC
  have hvar := hX.is_variety
  obtain ⟨hCsub, hCz⟩ := hreg z hzX
  have hpq := hCz.resolve_left h1
  obtain ⟨P⟩ := hLM z hzX
  have hadm : AdmissibleCenter π II C z := (hgood z hzX h1).2
  obtain ⟨⟨i, hCi⟩, -⟩ := hadm P
  have he0 : ((P.coordinates.e i : Kˣ) : K) ≠ 0 := Units.ne_zero _
  have he : ((P.coordinates.e i : Kˣ) : K) ∈ C z := by
    rw [hCi]
    exact Submodule.subset_span (Set.mem_insert _ _)
  have hspan : _root_.Desingularization.LogRegularModels.spanIn z (C z) = C z := by
    rw [hCi]
    exact congrArg (fun s : Submodule ↥z K => (s : Set K)) (Submodule.span_eq _)
  obtain ⟨hz₁m, hz₁l, -⟩ := hz₁
  obtain ⟨hz₂m, hz₂l, -⟩ := hz₂
  have hdiv₁ := hcg K X π II C ρ₀ hin hC z hzX h1 P i hCi z₁ hz₁m hd₁ hz₁l
  have hdiv₂ := hcg K X π II C ρ₀ hin hC z hzX h1 P i hCi z₂ hz₂m hd₂ hz₂l
  have chart : ∀ z' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X C, _root_.Desingularization.LogRegularModels.Dominates z' z →
      IsLocalSubalgebra z' ∧ ∃ j ∈ C z, j ≠ 0 ∧ z' ∈ _root_.Desingularization.LogRegularModels.spec
        (_root_.Desingularization.LogRegularModels.normalization (Algebra.adjoin k (↑z ∪ (fun f => f / j) '' C z))) := by
    intro z' hz' hdz
    have hloc :=
      (_root_.Desingularization.WeakFactorization.MonomialTowers.TowerComposition.isLocal_and_dominates_of_mem_normalizedBlowup hz').1
    obtain ⟨R, hRX, j, hj, hj0, A, hA, hzA, hdR⟩ := hz'
    have hRz : R = z := nvp.dom_eq hvar hRX hzX hloc hdR hdz
    subst hRz
    subst hA
    exact ⟨hloc, j, hj, hj0, hzA⟩
  have hpt := _root_.Desingularization.SemistableReduction.SchemeModels.RegularParameters.isPoint_of_mem hvar hzX
  obtain ⟨hzloc, -, hzsff, -⟩ := ssp.pt hpt
  have : IsLocalRing ↥z := ssp.loc_iff.1 hzloc
  have hzreg : IsRegularLocalRing ↥z :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncRegularity.isRegularLocalRing_and_exists_params_of_snc
      ssp (_root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.dimensionFormulaAtPoint k)
      π z hpt (hX.snc z hzX)).1
  obtain ⟨hloc₁, j₁, hj₁, hj₁0, hs₁⟩ := chart z₁ hz₁m hd₁
  obtain ⟨hloc₂, j₂, hj₂, hj₂0, hs₂⟩ := chart z₂ hz₂m hd₂
  obtain ⟨hB₁, hz₁B⟩ := mem_spec_adjoin_div_of_chart k hzreg hCsub hspan hpq.1 hpq.2 hzsff he he0 hj₁ hj₁0
    hloc₁ hd₁ hdiv₁.2.1 hs₁
  obtain ⟨hB₂, hz₂B⟩ := mem_spec_adjoin_div_of_chart k hzreg hCsub hspan hpq.1 hpq.2 hzsff he he0 hj₂ hj₂0
    hloc₂ hd₂ hdiv₂.2.1 hs₂
  have hY : ∀ u ∈ (fun j => P.coordinates.y (P.unit j)) '' hullIndices P,
      HasCommonResidue z z₁ z₂ (u / ((P.coordinates.e i : Kˣ) : K)) := by
    rintro u ⟨j, hj, rfl⟩
    exact Domination.hasCommonResidue_of_mem_nonUnits hloc₁ hloc₂ hd₁ hd₂ (hdiv₁.2.2 j hj) (hdiv₂.2.2 j hj)
  have hfe : ∀ f ∈ C z, HasCommonResidue z z₁ z₂ (f / ((P.coordinates.e i : Kˣ) : K)) := by
    intro f hf
    rw [hCi] at hf
    exact Domination.hasCommonResidue_spanIn_div hloc₁ hloc₂ hd₁ hd₂ he0 hY f hf
  have hBres : ∀ b ∈ Algebra.adjoin k (↑z ∪ (fun f => f / ((P.coordinates.e i : Kˣ) : K)) '' C z),
      HasCommonResidue z z₁ z₂ b := by
    refine Domination.hasCommonResidue_adjoin hloc₁ hloc₂ hd₁ hd₂ ?_
    rintro _ ⟨f, hf, rfl⟩
    exact hfe f hf
  obtain ⟨p₁, hp₁, hp₁i, hz₁eq, -⟩ := ssp.atPrime hB₁ hz₁B
  obtain ⟨p₂, hp₂, hp₂i, hz₂eq, -⟩ := ssp.atPrime hB₂ hz₂B
  have hpe : p₁ = p₂ := by
    ext a
    rw [hp₁i, hp₂i]
    have h := Domination.mem_nonUnits_iff_of_hasCommonResidue hloc₁ hloc₂ hd₁ hd₂ (hBres a a.2)
    constructor
    · intro hn
      exact (key.1 (h.1 (key.2 ⟨hB₁ a.2, hn⟩))).2
    · intro hn
      exact (key.1 (h.2 (key.2 ⟨hB₂ a.2, hn⟩))).2
  rw [hz₁eq, hz₂eq, hpe]

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup
