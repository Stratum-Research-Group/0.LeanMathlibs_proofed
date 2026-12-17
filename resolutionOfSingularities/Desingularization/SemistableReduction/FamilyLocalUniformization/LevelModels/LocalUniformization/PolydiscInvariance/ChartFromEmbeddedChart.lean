import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.PullbackChartFiniteness
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.ValuedFieldConsequences
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart
universe u

namespace PullbackChart
variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def pullbackChart [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η where
  r := C'.r
  c := C'.c
  d := C'.s
  R := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChartRing P C'
  x := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackXCoord P C'
  y := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackYCoord P C'
  W := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackWCoord P C'
  pt := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isPoint_pullbackChartRing hP.normValuation_algebraMap hg hRF hL C'
  cen := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.hasCenter_pullbackChartRing hP C'
  x_ne := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackXCoord_ne_zero hL C'
  ϖ := C'.π
  ϖne := C'.pi_ne
  ϖlt := by rw [← hP.normValuation_algebraMap]; exact C'.pi_lt
  x0 := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pi_div_prod_pullbackXCoord_mem hL C' hP.normValuation_algebraMap
  maxl := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.nonunitsIn_pullbackChartRing_eq_span hL C' hP.normValuation_algebraMap
  res := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isResidueTranscendenceBasis_pullbackWCoord hL C' hP.normValuation_algebraMap
  sep := fun f hf => by
    obtain ⟨q, hq, h1, h2⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.exists_isPrimitive_aeval_nonunit_pderiv_isUnit hL C' hP.normValuation_algebraMap hf
    exact ⟨q, hq.1, h1, h2⟩
  dim := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.trdeg_eq_add_numCoords hL C'

theorem isChart_pullbackChart [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) : (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChart hP hg hRF hL C').IsChart := by
  have hc := hP.normValuation_algebraMap
  have hE : Algebra.EssFiniteType k L :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (P.equivFieldRange.trans (IntermediateField.equivOfEq (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.eq_fieldRange hL).symm))).1 hK
  have hAb := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality (k := k) (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hg) L hE (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.isAdmissibleBase hg)
  have hx : ∀ i, η.v (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackXCoord P C' i) = ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (C'.x i) : ℝ≥0) : ℝ) := fun i => by rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.toFun_eq_normValuation_of_isIsometricEmbedding hP, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_pullbackXCoord hL C']
  refine ⟨hP.1, fun γ a hγ ha => ?_, fun f hf => ?_, fun f hf => ?_, rfl⟩
  · change ∏ i, η.v (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackXCoord P C' i) ^ a i = ((vk γ : NNReal) : ℝ) at ha
    simp only [hx] at ha
    apply C'.valIndep.2 a γ hγ
    show ∏ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (C'.x i) ^ a i = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ)
    rw [hc]
    exact_mod_cast ha
  · obtain ⟨n, γ, a, hn, hγ, he⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.exists_pow_eq_mul_prod_pow_of_valuesMulIndependent hAb.1 C'.r_eq C'.x (fun i => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_field_of_mem_ring C' _ (C'.x_mem i).1) C'.valIndep
      (P f) ((hL _).2 ⟨f, rfl⟩) (by simpa using hf)
    refine ⟨n, γ, a, hn, hγ, ?_⟩
    change η.v f ^ n = ((vk γ : NNReal) : ℝ) * ∏ i, η.v (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackXCoord P C' i) ^ a i
    simp only [hx, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.toFun_eq_normValuation_of_isIsometricEmbedding hP f]
    rw [← hc]
    exact_mod_cast he
  · change η.v f ≤ 1 at hf
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.toFun_eq_normValuation_of_isIsometricEmbedding hP] at hf
    have hf' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P f) ≤ 1 := by exact_mod_cast hf
    obtain ⟨p, hp1, ⟨d, hd⟩, hlt⟩ := Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.exists_aeval_lt_one_of_residuesAlgebraicIndependent hAb.2.1 C'.s_eq C'.W (fun i => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_field_of_mem_ring C' _ (C'.W_mem i))
      (fun j => Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.le_one_of_mem_ring C' _ (C'.W_mem j)) (P f) ((hL _).2 ⟨f, rfl⟩) hf'
    have hp : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk p := ⟨fun m => by rw [← hc]; exact hp1 m, d, by rw [← hc]; exact hd⟩
    refine ⟨rename (_root_.finSuccEquiv C'.s) p, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isPrimitive_rename _ hp, ?_⟩
    change η.v (aeval (fun o => Option.elim o f (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackWCoord P C')) _) < 1
    rw [Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.toFun_eq_normValuation_of_isIsometricEmbedding hP, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_aeval_optionElim_pullbackWCoord hL C', Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.aeval_optionElim_rename_finSuccEquiv]
    exact_mod_cast hlt

theorem isImageChart_pullbackChart [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P)
    (hg : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω).comap (algebraMap k Ω))) (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) (hL : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageField P L) (C' : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) L) :
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsImageChart P (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChart hP hg hRF hL C') C' := by
  refine ⟨?_, rfl, rfl, rfl, fun i => (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_pullbackXCoord hL C' i).symm, fun i => (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_pullbackYCoord hL C' i).symm,
    fun i => (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_pullbackWCoord hL C' i).symm⟩
  ext z
  constructor
  · intro hz
    exact ⟨Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv P z, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.partialInv_mem_pullbackChartRing hP.normValuation_algebraMap hL C' hz, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.apply_partialInv_of_mem_ring hL C' hz⟩
  · rintro ⟨f, hf, rfl⟩
    exact (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.mem_pullbackChartRing hP.normValuation_algebraMap C').1 hf
end PullbackChart

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsChartOfEmbeddedChart_of_normalizationIsFG (hRF : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationIsFG vk) : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsChartOfEmbeddedChart vk := by
  intro K _ _ Ω _ _ _ _ η P L hP hL hK hg C'
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.pullbackChart hP hg hRF hL C', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isChart_pullbackChart hP hg hRF hL hK C', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.isImageChart_pullbackChart hP hg hRF hL C'⟩
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls
