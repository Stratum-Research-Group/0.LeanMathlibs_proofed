import Desingularization.WeakFactorization.StarSubdivision.StarPoints
import Desingularization.WeakFactorization.ToricRealization.LaurentMonomials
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
open scoped BigOperators

namespace Desingularization.WeakFactorization.StarSubdivision
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialGenerators Desingularization.WeakFactorization Desingularization.WeakFactorization

universe u

private theorem aux_isUnitIn_mul {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {a b : K}
    (ha : _root_.Desingularization.LogRegularModels.IsUnitIn R a)
    (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

private theorem aux_isUnitIn_one {k K : Type u} [Field k] [Field K] [Algebra k K]
    (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

private theorem aux_not_isUnitIn_add {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} (hloc : IsLocalSubalgebra R) {p q : K} (hp : p ∈ R)
    (hpu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R p)
    (hqu : ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R q) :
    ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R (p + q) := by
  intro hw
  obtain ⟨hw1, hw0, hwinv⟩ := hw
  have hp' : p * (p + q)⁻¹ ∈ R := R.mul_mem hp hwinv
  rcases hloc _ hp' with h | h
  · apply hpu
    have e : p = p * (p + q)⁻¹ * (p + q) := by
      rw [mul_assoc, inv_mul_cancel₀ hw0, mul_one]
    rw [e]
    exact aux_isUnitIn_mul h ⟨hw1, hw0, hwinv⟩
  · apply hqu
    have e : q = (1 - p * (p + q)⁻¹) * (p + q) := by
      rw [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw0, mul_one]
      ring
    rw [e]
    exact aux_isUnitIn_mul h ⟨hw1, hw0, hwinv⟩

private theorem exists_unit {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R R' : Subalgebra k K} (hloc : IsLocalSubalgebra R') (hRR' : R ≤ R') {S : Set K} {j : K}
    (hj : j ∈ _root_.Desingularization.LogRegularModels.spanIn R S) (hj0 : j ≠ 0)
    (hS : ∀ s ∈ S, s / j ∈ R') :
    ∃ s ∈ S, _root_.Desingularization.LogRegularModels.IsUnitIn R' (s / j) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ y ∈ Submodule.span R S, y / j ∈ R' ∧
      ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (y / j) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem s hs => exact ⟨hS s hs, hcon s hs⟩
    | zero =>
      refine ⟨by rw [zero_div]; exact R'.zero_mem, fun h => ?_⟩
      obtain ⟨-, h0, -⟩ := h
      exact h0 (zero_div j)
    | add a b _ _ ha hb =>
      rw [add_div]
      exact ⟨R'.add_mem ha.1 hb.1, aux_not_isUnitIn_add hloc ha.1 ha.2 hb.2⟩
    | smul r a _ ha =>
      have e : (r • a) / j = (r : K) * (a / j) := by
        rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
      rw [e]
      refine ⟨R'.mul_mem (hRR' r.2) ha.1, fun h => ha.2 ?_⟩
      obtain ⟨h1, h2, h3⟩ := h
      have hr : (r : K) ≠ 0 := left_ne_zero_of_mul h2
      refine ⟨ha.1, right_ne_zero_of_mul h2, ?_⟩
      have e2 : (a / j)⁻¹ = (r : K) * ((r : K) * (a / j))⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      rw [e2]
      exact R'.mul_mem (hRR' r.2) h3
  have h := key j hj
  rw [div_self hj0] at h
  exact h.2 (aux_isUnitIn_one R')

private theorem aux_div_mem_of_mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R T : Subalgebra k K} (hRT : R ≤ T) {S : Set K} {j c : K}
    (hS : ∀ s ∈ S, s / j ∈ T) (hc : c ∈ _root_.Desingularization.LogRegularModels.spanIn R S) :
    c / j ∈ T := by
  have hc' : c ∈ Submodule.span R S := hc
  clear hc
  induction hc' using Submodule.span_induction with
  | mem s hs => exact hS s hs
  | zero => rw [zero_div]; exact T.zero_mem
  | add a b _ _ ha hb => rw [add_div]; exact T.add_mem ha hb
  | smul r a _ ha =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]
    exact T.mul_mem (hRT r.2) ha

private theorem mem_spanIn {k K : Type u} [Field k] [Field K] [Algebra k K]
    {R : Subalgebra k K} {S : Set K} {t : K} (ht : t ∈ S) :
    t ∈ _root_.Desingularization.LogRegularModels.spanIn R S :=
  Submodule.subset_span ht

private theorem aux_le_normalization {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) : A ≤ _root_.Desingularization.LogRegularModels.normalization A := by
  intro y hy
  exact Algebra.subset_adjoin (isIntegral_algebraMap (R := A) (A := K) (x := ⟨y, hy⟩))

private theorem isIntegral_mem_of_mem_nb {k K : Type u} [Field k] [Field K] [Algebra k K]
    {W : _root_.Desingularization.LogRegularModels.Model k K}
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {T : Subalgebra k K}
    (hT : T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) (z : K)
    (hz : IsIntegral T z) : z ∈ T := by
  obtain ⟨R, -, j, -, -, A, rfl, hTA, -⟩ := hT
  exact _root_.Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.mem_of_isIntegral_of_mem_spec_normalize hTA hz

private theorem mem_nb {k K : Type u} [Field k] [Field K] [Algebra k K]
    (ssp : SubalgebraSpectrumProperties k)
    {W : _root_.Desingularization.LogRegularModels.Model k K}
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R T : Subalgebra k K} {j : K}
    (hR : R ∈ W) (hj : j ∈ J R) (hj0 : j ≠ 0)
    (hTR : _root_.Desingularization.LogRegularModels.Dominates T R)
    (hTloc : IsLocalSubalgebra T) (hTic : ∀ z : K, IsIntegral T z → z ∈ T)
    (hdiv : ∀ c ∈ J R, c / j ∈ T)
    (hden : ∀ B : Subalgebra k K, R ≤ B → (∀ c ∈ J R, c / j ∈ B) →
      ∀ y ∈ T, _root_.Desingularization.WeakFactorization.ToricRealization.HasUnitDenominator B T y) :
    T ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J := by
  refine ⟨R, hR, j, hj, hj0, _, rfl, ?_, hTR⟩
  have hle : _root_.Desingularization.LogRegularModels.normalization
      (Algebra.adjoin k ((R : Set K) ∪ (fun f => f / j) '' J R)) ≤ T := by
    apply _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.RegularSncBlowups.IntegralClosureBlowup.normalization_le _ hTic
    rw [Algebra.adjoin_le_iff]
    rintro z (hz | ⟨c, hc, rfl⟩)
    · exact hTR.1 hz
    · exact hdiv c hc
  refine _root_.Desingularization.WeakFactorization.ToricRealization.mem_spec_of_hasUnitDenominator ssp hle
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_self hTloc)
    (hden _ ?_ ?_)
  · exact fun z hz => aux_le_normalization _ (Algebra.subset_adjoin (Or.inl hz))
  · exact fun c hc => aux_le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩))

theorem star_subdivision_step_of_dictionary (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (hX : ExistsDivisorCoordinates k) (hD : RayComponentDictionary k)
    (hR : _root_.Desingularization.WeakFactorization.ToroidalFans.ToricModelRealization k) : _root_.Desingularization.WeakFactorization.ToroidalFans.StarSubdivisionStep k := by
  classical
  intro K _ _ X D m ξ Δ₀ Δ₁ Δ₂ τ hS hF h1r h1p h2r h2p hstar
  have ssp := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have nvp := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have cip := _root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k
  have hstar₀ := hstar
  obtain ⟨hτmem, hτcard, hcones⟩ := hstar
  have hτne : τ.Nonempty := Finset.card_pos.mp (by omega)
  have adm₁ := admissibleModel_toricModel hR hS hF h1r h1p
  have hic : ∀ T ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₂, ∀ z : K, IsIntegral T z → z ∈ T := by
    obtain ⟨KK, -, -, hKK, -⟩ := hR K X D m ξ Δ₀ Δ₂ hS hF h2r h2p
    intro T hT z hz
    rw [hKK] at hT
    exact isIntegral_mem_of_mem_nb hT z hz
  refine ⟨stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ,
    stratumIdeal_regularCentre hX hD hS hF h1r h1p adm₁ hτne,
    one_mem_stratumIdeal_of_one_mem hX hD hS hF h1r h1p adm₁ hτne, ?_⟩
  have hsub : _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₂ ⊆ _root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) (stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ) := by
    intro T hT
    have hTic := hic T hT
    obtain ⟨R₀, σ', hW⟩ := mem_toricModel_iff.mp hT
    have hTloc := hW.isLocal
    obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hS hW.mem
    rcases (hcones σ').mp hW.cone_mem with ⟨hσ'1, hτσ'⟩ | ⟨ρ, hρ1, hτρ, hρτ1, rfl⟩
    · 
      have hW1 : ChartWitness X D ξ Δ₁ R₀ σ' T :=
        ⟨hW.mem, hσ'1, hW.cone_subset, hW.mem_spec_adjoin, hW.dominates⟩
      have hT1 := hW1.mem_toricModel
      have hCT : ∀ c ∈ T, c ∈ stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ T := fun c hc =>
        ⟨hc, fun η hη hTη => absurd (le_coneStratum hX hD hS hF h1r h1p adm₁ hW1 hx hη hTη).1 hτσ'⟩
      refine mem_nb ssp hT1 (hCT 1 T.one_mem) one_ne_zero ⟨le_rfl, fun _ h => h⟩ hTloc hTic
        (fun c hc => by rw [div_one]; exact hc.1) (fun B hTB _ y hy => ⟨1, B.one_mem, aux_isUnitIn_one T, ?_⟩)
      rw [one_mul]
      exact hTB hy
    · 
      have hρσ : ρ ⊆ ρ ∪ τ := Finset.subset_union_left
      have hτσ : τ ⊆ ρ ∪ τ := Finset.subset_union_right
      obtain ⟨v0, hv0τ, hv0ρ⟩ := Finset.not_subset.mp hτρ
      obtain ⟨b, hb⟩ := Δ₁.unimodular (ρ ∪ τ) hρτ1
      have hcs' := hW.cone_subset
      have hgen : ∀ v ∈ ρ ∪ τ, ∀ i, 0 ≤ v i ∧ (¬ R₀ ≤ ξ i → v i = 0) := by
        intro v hv i
        rcases Finset.mem_union.mp hv with hv | hv
        · exact generator_coord_of_cone_subset_localCone hcs' (Finset.mem_insert_of_mem hv) i
        · have hnn : ∀ w ∈ τ, 0 ≤ w i := fun w hw => generator_nonneg hF h1r hτmem hw i
          refine ⟨hnn v hv, fun hi => ?_⟩
          have h0 := (generator_coord_of_cone_subset_localCone hcs' (Finset.mem_insert_self _ ρ) i).2 hi
          rw [Finset.sum_apply] at h0
          exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 v hv
      have hcsσ := cone_subset_localCone_of_generators ξ R₀ hgen
      have hAT : Algebra.adjoin k ((R₀ : Set K) ∪
          _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀ (ρ ∪ τ)) ≤ T := by
        rw [adjoin_dual_monomials_le_iff hS hW.mem hx hcsσ]
        refine ⟨hW.dominates.1, fun χ hχ => hW.laurent_monomial_mem hS hx χ ?_⟩
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [pairing_sum_right]
          exact Finset.sum_nonneg fun w hw => hχ w (hτσ hw)
        · exact hχ v (hρσ hv)
      obtain ⟨R, hRA, hTR, hRR₀⟩ := exists_centre_dominated hTloc hAT
        (fun z hz => Algebra.subset_adjoin (Or.inl hz)) hW.dominates.2
      have hWR : ChartWitness X D ξ Δ₁ R₀ (ρ ∪ τ) R := ⟨hW.mem, hρτ1, hcsσ, hRA, hRR₀⟩
      have hR1 := hWR.mem_toricModel
      have hpair : ∀ v ∈ ρ ∪ τ, ∀ w ∈ ρ ∪ τ, pairing (dualVectorOf b v) w = if w = v then 1 else 0 :=
        fun v hv w hw => pairing_dualVectorOf b (hb hv) (hb hw)
      have hpsum : ∀ v ∈ ρ ∪ τ, pairing (dualVectorOf b v) (∑ w ∈ τ, w) = if v ∈ τ then 1 else 0 :=
        fun v hv => pairing_dualVectorOf_sum hb hτσ hv
      have hxuR : ∀ v ∈ ρ ∪ τ, LogCharts.laurentMonomial x (dualVectorOf b v) ∈ R := by
        intro v hv
        refine hWR.laurent_monomial_mem hS hx _ fun w hw => ?_
        rw [hpair v hv w hw]
        split_ifs <;> norm_num
      have hCR : ∀ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ η → R ≤ η →
          stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ R =
            _root_.Desingularization.LogRegularModels.spanIn R ((fun ρ' => LogCharts.laurentMonomial x (dualVectorOf b ρ')) '' ↑τ) :=
        fun η hη hRη => (stratumIdeal_eq_closure hX hD hS hF h1r h1p adm₁ hR1 hη hRη).trans
          (coneStratum_closure hX hD hS hF h1r h1p adm₁ hWR hx hb hη hRη).1
      have hxuC : ∀ v ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b v) ∈
          stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ R := by
        intro v hv
        refine ⟨hxuR v (hτσ hv), fun η hη hRη => ?_⟩
        have h3 : LogCharts.laurentMonomial x (dualVectorOf b v) ∈
            stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ R := by
          rw [hCR η hη hRη]
          exact mem_spanIn (Set.mem_image_of_mem _ hv)
        exact h3.2 η hη hRη
      have hj := hxuC v0 hv0τ
      have hj0 := laurent_monomial_ne_zero x (dualVectorOf b v0)
      have hdiffT : ∀ v ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b v - dualVectorOf b v0) ∈ T := by
        intro v hv
        refine hW.laurent_monomial_mem hS hx _ fun w hw => ?_
        rw [pairing_sub_left]
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [hpsum v (hτσ hv), hpsum v0 (hτσ hv0τ), if_pos hv, if_pos hv0τ]
          norm_num
        · rw [hpair v (hτσ hv) w (hρσ hw), hpair v0 (hτσ hv0τ) w (hρσ hw),
            if_neg (fun (h : w = v0) => hv0ρ (h ▸ hw))]
          split_ifs <;> norm_num
      have hdiv : ∀ c ∈ stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ R,
          c / LogCharts.laurentMonomial x (dualVectorOf b v0) ∈ T := by
        intro c hc
        by_cases hη : ∃ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ η ∧ R ≤ η
        · obtain ⟨η, hη, hRη⟩ := hη
          rw [hCR η hη hRη] at hc
          refine aux_div_mem_of_mem_spanIn hTR.1 ?_ hc
          rintro s ⟨v, hv, rfl⟩
          show LogCharts.laurentMonomial x (dualVectorOf b v) /
            LogCharts.laurentMonomial x (dualVectorOf b v0) ∈ T
          rw [← laurent_monomial_sub]
          exact hdiffT v hv
        · have hnot : ¬ ∀ ρ' ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b ρ') ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
            fun h => hη (exists_coneStratum hD hS hF h1r h1p adm₁ hWR hx hb hτσ h)
          push Not at hnot
          obtain ⟨ρ1, hρ1τ, hρ1⟩ := hnot
          have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial x (dualVectorOf b ρ1)) := by
            by_contra hcon
            exact hρ1 ⟨hxuR ρ1 (hτσ hρ1τ), hcon⟩
          have h1 := laurent_monomial_ne_zero x (dualVectorOf b ρ1)
          have e : c / LogCharts.laurentMonomial x (dualVectorOf b v0) =
              c * LogCharts.laurentMonomial x (dualVectorOf b ρ1 - dualVectorOf b v0) *
                (LogCharts.laurentMonomial x (dualVectorOf b ρ1))⁻¹ := by
            rw [laurent_monomial_sub]
            field_simp
          rw [e]
          exact T.mul_mem (T.mul_mem (hTR.1 hc.1) (hdiffT ρ1 hρ1τ)) (hTR.1 hunit.2.2)
      refine mem_nb ssp hR1 hj hj0 hTR hTloc hTic hdiv ?_
      intro B hRB hCB y hy
      have hB1 : ∀ χ : Fin m → ℤ, (∀ v ∈ ρ ∪ τ, 0 ≤ pairing χ v) → LogCharts.laurentMonomial x χ ∈ B :=
        fun χ hχ => hRB (hWR.laurent_monomial_mem hS hx χ hχ)
      have hB2 : ∀ v ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b v - dualVectorOf b v0) ∈ B := by
        intro v hv
        rw [laurent_monomial_sub]
        exact hCB _ (hxuC v hv)
      have hstarB := mem_star_chart B x (dualVectorOf b) hτσ hpair hv0τ hB1 hB2
      have hδpair : ∀ (cf : (Fin m → ℤ) → ℤ) (w : Fin m → ℤ),
          pairing (∑ v ∈ (τ \ ρ).erase v0, cf v • (dualVectorOf b v - dualVectorOf b v0)) w =
            ∑ v ∈ (τ \ ρ).erase v0, cf v * (pairing (dualVectorOf b v) w - pairing (dualVectorOf b v0) w) := by
        intro cf w
        rw [pairing_sum_left]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [pairing_smul_left, pairing_sub_left]
      have hEτ : ∀ v ∈ (τ \ ρ).erase v0, v ∈ τ ∧ v ∉ ρ ∧ v ≠ v0 := by
        intro v hv
        obtain ⟨hne, hv⟩ := Finset.mem_erase.mp hv
        obtain ⟨hvτ, hvρ⟩ := Finset.mem_sdiff.mp hv
        exact ⟨hvτ, hvρ, hne⟩
      have hδρτ : ∀ cf : (Fin m → ℤ) → ℤ,
          pairing (∑ v ∈ (τ \ ρ).erase v0, cf v • (dualVectorOf b v - dualVectorOf b v0)) (∑ w ∈ τ, w) = 0 := by
        intro cf
        rw [hδpair]
        refine Finset.sum_eq_zero fun v hv => ?_
        obtain ⟨hvτ, -, -⟩ := hEτ v hv
        rw [hpsum v (hτσ hvτ), hpsum v0 (hτσ hv0τ), if_pos hvτ, if_pos hv0τ]
        ring
      have hδρ : ∀ cf : (Fin m → ℤ) → ℤ, ∀ w ∈ ρ,
          pairing (∑ v ∈ (τ \ ρ).erase v0, cf v • (dualVectorOf b v - dualVectorOf b v0)) w = 0 := by
        intro cf w hw
        rw [hδpair]
        refine Finset.sum_eq_zero fun v hv => ?_
        obtain ⟨hvτ, hvρ, -⟩ := hEτ v hv
        rw [hpair v (hτσ hvτ) w (hρσ hw), hpair v0 (hτσ hv0τ) w (hρσ hw),
          if_neg (fun (h : w = v) => hvρ (h ▸ hw)), if_neg (fun (h : w = v0) => hv0ρ (h ▸ hw))]
        ring
      have hδE : ∀ cf : (Fin m → ℤ) → ℤ, ∀ w ∈ (τ \ ρ).erase v0,
          pairing (∑ v ∈ (τ \ ρ).erase v0, cf v • (dualVectorOf b v - dualVectorOf b v0)) w = cf w := by
        intro cf w hw
        obtain ⟨hwτ, -, hwv0⟩ := hEτ w hw
        rw [hδpair, Finset.sum_eq_single w]
        · rw [hpair w (hτσ hwτ) w (hτσ hwτ), hpair v0 (hτσ hv0τ) w (hτσ hwτ), if_pos rfl, if_neg hwv0]
          ring
        · intro v hv hvw
          obtain ⟨hvτ, -, -⟩ := hEτ v hv
          rw [hpair v (hτσ hvτ) w (hτσ hwτ), hpair v0 (hτσ hv0τ) w (hτσ hwτ), if_neg (Ne.symm hvw),
            if_neg hwv0]
          ring
        · intro h
          exact absurd hw h
      have hσ''mem : ∀ w ∈ insert (∑ v ∈ τ, v) ((ρ ∪ τ).erase v0),
          w = ∑ v ∈ τ, v ∨ w ∈ ρ ∨ w ∈ (τ \ ρ).erase v0 := by
        intro w hw
        rcases Finset.mem_insert.mp hw with h | h
        · exact Or.inl h
        · obtain ⟨hne, hw'⟩ := Finset.mem_erase.mp h
          rcases Finset.mem_union.mp hw' with h' | h'
          · exact Or.inr (Or.inl h')
          · by_cases hwρ : w ∈ ρ
            · exact Or.inr (Or.inl hwρ)
            · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hne, Finset.mem_sdiff.mpr ⟨h', hwρ⟩⟩))
      have hunitT : ∀ ψ : Fin m → ℤ, (∀ v ∈ insert (∑ v ∈ τ, v) ρ, pairing ψ v = 0) →
          _root_.Desingularization.LogRegularModels.IsUnitIn T (LogCharts.laurentMonomial x ψ) := by
        intro ψ hψ
        refine ⟨hW.laurent_monomial_mem hS hx ψ fun v hv => (hψ v hv).ge, laurent_monomial_ne_zero x ψ, ?_⟩
        have e : (LogCharts.laurentMonomial x ψ)⁻¹ = LogCharts.laurentMonomial x (0 - ψ) := by
          rw [laurent_monomial_sub, laurent_monomial_zero, one_div]
        rw [e]
        refine hW.laurent_monomial_mem hS hx _ fun v hv => ?_
        rw [pairing_sub_left, hψ v hv]
        simp [pairing]
      obtain ⟨p, hp, hTeq⟩ := hW.mem_spec_adjoin
      have hA' : ∀ g ∈ Algebra.adjoin k ((R₀ : Set K) ∪
          _root_.Desingularization.WeakFactorization.ToroidalFans.dualConeMonomials D ξ R₀
            (insert (∑ v ∈ τ, v) ρ)),
          _root_.Desingularization.WeakFactorization.ToricRealization.HasUnitDenominator B T g := by
        intro g hg
        refine _root_.Desingularization.WeakFactorization.ToricRealization.hasUnitDenominator_adjoin ?_ hg
        rintro g (hg | hg)
        · exact ⟨1, B.one_mem, aux_isUnitIn_one T, by rw [one_mul]; exact hRB (hRR₀.1 hg)⟩
        · obtain ⟨c, hc, χ, rfl, hχ⟩ := exists_unit_mul_of_mem_dual_monomials hx hW.cone_subset hg
          refine ⟨LogCharts.laurentMonomial x
            (∑ v ∈ (τ \ ρ).erase v0, |pairing χ v| • (dualVectorOf b v - dualVectorOf b v0)), ?_, ?_, ?_⟩
          · apply hstarB
            intro w hw
            rcases hσ''mem w hw with rfl | hw | hw
            · exact (hδρτ _).ge
            · exact (hδρ _ w hw).ge
            · rw [hδE _ w hw]
              exact abs_nonneg _
          · apply hunitT
            intro v hv
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact hδρτ _
            · exact hδρ _ v hv
          · rw [mul_left_comm, ← laurent_monomial_add]
            refine B.mul_mem (hRB (hRR₀.1 hc.1)) (hstarB _ fun w hw => ?_)
            rw [pairing_add_left]
            rcases hσ''mem w hw with rfl | hw | hw
            · rw [hδρτ, zero_add]
              exact hχ _ (Finset.mem_insert_self _ _)
            · rw [hδρ _ w hw, zero_add]
              exact hχ w (Finset.mem_insert_of_mem hw)
            · rw [hδE _ w hw]
              have := neg_abs_le (pairing χ w)
              linarith
      rw [hTeq] at hy
      refine _root_.Desingularization.WeakFactorization.ToricRealization.hasUnitDenominator_adjoin ?_ hy
      rintro g (hg | ⟨bb, hbb, rfl⟩)
      · exact hA' g hg
      · obtain ⟨s, hsB, hsT, hsb⟩ := hA' bb bb.2
        have hbb0 : (bb : K) ≠ 0 := by
          intro h0
          apply hbb
          rw [ZeroMemClass.coe_eq_zero.mp h0]
          exact p.zero_mem
        have hbbT : (bb : K) ∈ T := by
          rw [hTeq]
          exact Algebra.subset_adjoin (Or.inl bb.2)
        have hbbinv : (bb : K)⁻¹ ∈ T := by
          rw [hTeq]
          exact Algebra.subset_adjoin (Or.inr ⟨bb, hbb, rfl⟩)
        obtain ⟨hs1, hs2, hs3⟩ := hsT
        refine ⟨s * bb, hsb, ⟨T.mul_mem hs1 hbbT, mul_ne_zero hs2 hbb0, ?_⟩, ?_⟩
        · rw [mul_inv]
          exact T.mul_mem hs3 hbbinv
        · rw [mul_assoc, mul_inv_cancel₀ hbb0, mul_one]
          exact hsB
  have hNV : _root_.Desingularization.LogRegularModels.IsNormalVariety (_root_.Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) (stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ)) :=
    (_root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription.isNormalVariety_normalizedBlowup
      ssp nvp cip (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k) (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationInvariant k) (_root_.Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.gradingProperties k) adm₁.isVariety (isIdeal_stratumIdeal hX hD hS hF h1r h1p adm₁ hτne)).1
  refine Set.Subset.antisymm hsub ?_
  intro R' hR'
  have hR'loc : IsLocalSubalgebra R' :=
    _root_.Desingularization.WeakFactorization.MonomialFans.ModelComposition.isLocal_of_mem_variety ssp nvp hNV hR'
  suffices h : ∃ T ∈ _root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₂, _root_.Desingularization.LogRegularModels.Dominates R' T by
    obtain ⟨T, hT, hR'T⟩ := h
    obtain ⟨O, hOval, hOR'⟩ :=
      _root_.Desingularization.SemistableReduction.SchemeModels.ValuationCenters.exists_valuation_dominates hR'loc
    have heq := hNV.2 R' hR' T (hsub hT) O hOval hOR' (dominates_trans hOR' hR'T)
    rw [heq]
    exact hT
  obtain ⟨R, hR1, j, hj, hj0, A, rfl, hR'A, hR'R⟩ := hR'
  have hBR' := le_of_mem_spec hR'A
  have hdivR' : ∀ c ∈ stratumIdeal X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ R, c / j ∈ R' := fun c hc =>
    hBR' (aux_le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨c, hc, rfl⟩)))
  obtain ⟨R₀, σ, hWR⟩ := mem_toricModel_iff.mp hR1
  obtain ⟨x, hx⟩ := exists_divisorCoordinates hX hS hWR.mem
  by_cases hτσ : τ ⊆ σ
  · obtain ⟨b, hb⟩ := Δ₁.unimodular σ hWR.cone_mem
    have hxR : ∀ v ∈ σ, LogCharts.laurentMonomial x (dualVectorOf b v) ∈ R := by
      intro v hv
      refine hWR.laurent_monomial_mem hS hx _ fun w hw => ?_
      rw [pairing_dualVectorOf b (hb hv) (hb hw)]
      split_ifs <;> norm_num
    have hρ₀ : ∃ ρ₀ ∈ τ, ∀ ρ' ∈ τ,
        LogCharts.laurentMonomial x (dualVectorOf b ρ' - dualVectorOf b ρ₀) ∈ R' := by
      by_cases hη : ∃ η, IsConeStratum X D ξ (_root_.Desingularization.WeakFactorization.ToroidalFans.toricModel X D ξ Δ₁) τ η ∧ R ≤ η
      · obtain ⟨η, hη, hRη⟩ := hη
        have hCR := (stratumIdeal_eq_closure hX hD hS hF h1r h1p adm₁ hR1 hη hRη).trans
          (coneStratum_closure hX hD hS hF h1r h1p adm₁ hWR hx hb hη hRη).1
        rw [hCR] at hj hdivR'
        obtain ⟨s, hsS, hsunit⟩ := exists_unit hR'loc hR'R.1 hj hj0
          (fun s hs => hdivR' s (mem_spanIn hs))
        obtain ⟨ρ₀, hρ₀τ, rfl⟩ := hsS
        refine ⟨ρ₀, hρ₀τ, fun ρ' hρ' => ?_⟩
        obtain ⟨-, hu0, hu⟩ := hsunit
        have hq := hdivR' _ (mem_spanIn (Set.mem_image_of_mem
          (fun ρ'' => LogCharts.laurentMonomial x (dualVectorOf b ρ'')) hρ'))
        have e : LogCharts.laurentMonomial x (dualVectorOf b ρ' - dualVectorOf b ρ₀) =
            LogCharts.laurentMonomial x (dualVectorOf b ρ') / j *
              (LogCharts.laurentMonomial x (dualVectorOf b ρ₀) / j)⁻¹ := by
          rw [laurent_monomial_sub]
          have h1 := laurent_monomial_ne_zero x (dualVectorOf b ρ₀)
          field_simp
        rw [e]
        exact R'.mul_mem hq hu
      · have hnot : ¬ ∀ ρ' ∈ τ, LogCharts.laurentMonomial x (dualVectorOf b ρ') ∈ _root_.Desingularization.LogRegularModels.nonUnits R :=
          fun h => hη (exists_coneStratum hD hS hF h1r h1p adm₁ hWR hx hb hτσ h)
        push Not at hnot
        obtain ⟨ρ1, hρ1τ, hρ1⟩ := hnot
        have hunit : _root_.Desingularization.LogRegularModels.IsUnitIn R (LogCharts.laurentMonomial x (dualVectorOf b ρ1)) := by
          by_contra hcon
          exact hρ1 ⟨hxR ρ1 (hτσ hρ1τ), hcon⟩
        refine ⟨ρ1, hρ1τ, fun ρ' hρ' => ?_⟩
        rw [laurent_monomial_sub, div_eq_mul_inv]
        exact hR'R.1 (R.mul_mem (hxR ρ' (hτσ hρ')) hunit.2.2)
    obtain ⟨ρ₀, hρ₀τ, hdiff⟩ := hρ₀
    obtain ⟨T, hT, hR'T⟩ := star_subdivision_point hF h1r hstar₀ hS hWR.mem hWR.cone_mem
      hWR.cone_subset hx hb hτσ hρ₀τ hR'loc (le_trans hWR.dominates.1 hR'R.1)
      (fun z hz => hR'R.2 (hWR.dominates.2 hz))
      (fun χ hχ => hR'R.1 (hWR.laurent_monomial_mem hS hx χ hχ)) hdiff
    exact ⟨T, hT, hR'T⟩
  · have hW2 : ChartWitness X D ξ Δ₂ R₀ σ R :=
      ⟨hWR.mem, (hcones σ).mpr (Or.inl ⟨hWR.cone_mem, hτσ⟩), hWR.cone_subset, hWR.mem_spec_adjoin,
        hWR.dominates⟩
    exact ⟨R, hW2.mem_toricModel, hR'R⟩

end Desingularization.WeakFactorization.StarSubdivision

namespace Desingularization.WeakFactorization.ToroidalFans

universe u

theorem star_subdivision_step (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : StarSubdivisionStep k := by
  exact StarSubdivision.star_subdivision_step_of_dictionary k (coordinates_at_points k) (fan_model_dictionary k)
    (toric_model_realization k)

end Desingularization.WeakFactorization.ToroidalFans
