import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartAlgebraHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizationGradingInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealSheaves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureOfIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IntegralClosureIdealInvariance
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuativeCriterion
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.KrullDomain
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupUniversalProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ExtensionByClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupComp
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ValuationPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ModelProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.IdealNormsAndIntegralClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TubeSeparation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CompactChartTubes
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TubeTopology
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TrdegOfGradedAlgebras
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.BlowupOfBlowup
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.TrivialSeminorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.PowerSeriesExtensionOfCoeffSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormOfFiniteLevel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallCommutation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitSectionDenominators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CoefficientPreservation
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IntegerImage
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones

def IsArchimedeanSubalgebra {A K : Type*} [CommRing A] [Field K] [Algebra A K] (O : Subalgebra A K) : Prop :=
  ∀ x, x ∉ O → ∀ y, ∃ n : ℕ, y / x ^ n ∈ O

theorem IsArchimedeanSubalgebra.eq_or_eq_top_of_le {A K : Type*} [CommRing A] [Field K] [Algebra A K] {O : Subalgebra A K} (h : IsArchimedeanSubalgebra O)
    (O' : Subalgebra A K) (hle : O ≤ O') : O' = O ∨ O' = ⊤ := by
  by_cases hO : O' ≤ O
  · exact Or.inl (le_antisymm hO hle)
  · right
    obtain ⟨x, hx, hxO⟩ := SetLike.not_le_iff_exists.1 hO
    rw [eq_top_iff]
    intro y _
    obtain ⟨n, hn⟩ := h x hxO y
    have hx0 : x ≠ 0 := fun h0 => hxO (h0 ▸ O.zero_mem)
    have hy : y = y / x ^ n * x ^ n := by field_simp
    rw [hy]
    exact mul_mem (hle hn) (pow_mem hx n)

theorem seminormPoint_toFun_pow_of_ring_eq_top {k K : Type u} [Field k] [Field K] [Algebra k K] (w : Desingularization.LogRegularModels.SeminormPoint k K) (hw : w.R = ⊤) (x : K) (n : ℕ) :
    w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simpa using w.one
  | succ n ih => rw [pow_succ, w.mul _ (hw ▸ Algebra.mem_top) _ (hw ▸ Algebra.mem_top), ih, pow_succ]

theorem exists_isArchimedeanSubalgebra_dominates_of_isValuationSubalgebra {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] (O A₀ : Subalgebra k K) (hO : IsValuationSubalgebra O)
    (hfg : A₀.FG) (hfr : SpansFractionField A₀) (hle : A₀ ≤ O) (a : K) (ha : a ∈ A₀) (ha0 : a ≠ 0) (haO : a ∈ Desingularization.LogRegularModels.nonUnits O) :
    ∃ R₀ O' : Subalgebra k K, A₀ ≤ R₀ ∧ IsLocalSubalgebra R₀ ∧ Desingularization.LogRegularModels.Dominates O R₀ ∧ IsValuationSubalgebra O' ∧ Desingularization.LogRegularModels.Dominates O' R₀ ∧ O' ≠ ⊤ ∧ IsArchimedeanSubalgebra O' := by
  have hB := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties k
  have hN := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizationFinite k hfg hfr).1
  have hA₀N : A₀ ≤ Desingularization.LogRegularModels.normalization A₀ := fun x hx =>
    Algebra.subset_adjoin (show IsIntegral A₀ x from isIntegral_algebraMap (R := A₀) (x := ⟨x, hx⟩))
  have hNO : Desingularization.LogRegularModels.normalization A₀ ≤ O := Algebra.adjoin_le fun x hx => hB.normal_val.1 hx O hO hle
  obtain ⟨R₀, ⟨hR₀, hdom⟩, -⟩ := hB.centre (hB.val hO).1 hNO
  have hspec := hB.spec_iff.1 hR₀
  have hNR : Desingularization.LogRegularModels.normalization A₀ ≤ R₀ := hspec.2.1
  have haR : a ∈ Desingularization.LogRegularModels.nonUnits R₀ := ⟨hNR (hA₀N ha), fun hU => haO.2 ⟨haO.1, ha0, hdom.1 hU.2.2⟩⟩
  have hne : R₀ ≠ ⊤ := by
    intro h
    exact haR.2 ⟨haR.1, ha0, h ▸ Algebra.mem_top⟩
  obtain ⟨O', hV', hD', hdom'⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.valuativeCriterion k).dvr ⟨_, hN, hR₀⟩ hne
  obtain ⟨w, hwR, -, hw⟩ := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.valuativeCriterion k).ofDvr hV' hD'
  refine ⟨R₀, O', le_trans hA₀N hNR, hspec.1, hdom, hV', hdom', ?_, ?_⟩
  · intro h
    exact (hdom'.2 haR).2 ⟨(hdom'.2 haR).1, ha0, h ▸ Algebra.mem_top⟩
  · intro x hx y
    have hx1 : 1 < w.v x := not_le.1 fun h => hx ((hw x).2 h)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (w.v y) hx1
    refine ⟨n, (hw _).2 ?_⟩
    have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ O'.zero_mem)
    have h1 : y = y / x ^ n * x ^ n := by field_simp
    have h2 : w.v y = w.v (y / x ^ n) * w.v x ^ n := by
      conv_lhs => rw [h1]
      rw [w.mul _ (hwR ▸ Algebra.mem_top) _ (hwR ▸ Algebra.mem_top), seminormPoint_toFun_pow_of_ring_eq_top w hwR]
    have hpos : 0 < w.v x ^ n := pow_pos (lt_trans zero_lt_one hx1) n
    by_contra hcon
    have h3 : w.v x ^ n < w.v (y / x ^ n) * w.v x ^ n := by
      have h4 := mul_lt_mul_of_pos_right (not_le.1 hcon) hpos
      rwa [one_mul] at h4
    rw [← h2] at h3
    exact absurd hn (not_lt.2 h3.le)

end Desingularization.SemistableReduction.LevelIdeals
