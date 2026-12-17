import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.PullbackSubalgebraIsPoint
import Desingularization.SemistableReduction.AbhyankarInequality.HenselianValuationTheorems
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial Desingularization.SemistableReduction.CubeTranslations.PullbackChart
universe u

namespace PullbackChart
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {L : IntermediateField k Ω}

noncomputable def pullbackChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (C' : MonomialChart (normValuation Ω) L) : LogCoordinateSystem η where
  r := C'.r
  c := C'.c
  d := C'.s
  R := pullbackSubalgebra P C'
  x := pullbackXCoords P C'
  y := pullbackYCoords P C'
  W := pullbackWCoords P C'
  pt := isPoint_pullbackSubalgebra hP hL C'
  cen := hasCenter_pullbackSubalgebra hP C'
  x_ne := pullbackXCoords_ne_zero hL C'
  maxl := nonUnits_pullbackSubalgebra_eq_spanIn hL C'
  res := isResidueTranscendenceBasis_pullbackWCoords hL C'
  sep := fun f hf => by
    obtain ⟨q, -, h1, h2⟩ := exists_aeval_mem_nonUnits_pderiv_isUnitIn hL C' hf
    exact ⟨q, h1, h2⟩
  dim := trdeg_eq_numCoordinates hL C'

theorem normValuation_algebraMap_le_one (hP : IsIsometricEmbedding η P) : ∀ c : k, normValuation Ω (algebraMap k Ω c) ≤ 1 := by
  intro c
  by_cases hc : c = 0
  · simp [hc]
  · exact le_of_eq (isTrivialOnBase_normValuation hP c hc)

theorem isChart_pullbackChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L)
    (hK : Algebra.EssFiniteType k K) (C' : MonomialChart (normValuation Ω) L) : (pullbackChart hP hL C').IsChart := by
  have hE : Algebra.EssFiniteType k L :=
    (Algebra.EssFiniteType.iff_of_algEquiv
      (P.equivFieldRange.trans (IntermediateField.equivOfEq (eq_fieldRange hL).symm))).1 hK
  have hAb := ImmediateExtensions.HenselizationPropositions.abhyankarInequality (k := k) (isTrivialOnBase_normValuation hP) L hE (isTrivialOnBase_normValuation hP)
  have hx : ∀ i, η.v (pullbackXCoords P C' i) = ((normValuation Ω (C'.x i) : ℝ≥0) : ℝ) := fun i => by rw [toFun_eq_normValuation_map hP, apply_pullbackXCoords hL C']
  refine ⟨fun a ha => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · change ∏ i, η.v (pullbackXCoords P C' i) ^ a i = 1 at ha
    simp only [hx] at ha
    apply C'.valIndep.2
    exact_mod_cast ha
  · obtain ⟨n, a, hn, he⟩ := exists_pow_eq_prod_zpow_of_eq_rationalRank hAb.1 C'.r_eq C'.x (fun i => mem_of_mem_localRing C' _ (C'.x_mem i).1) C'.valIndep
      (P f) ((hL _).2 ⟨f, rfl⟩) (by simpa using hf)
    refine ⟨n, a, hn, ?_⟩
    change η.v f ^ n = ∏ i, η.v (pullbackXCoords P C' i) ^ a i
    simp only [hx, toFun_eq_normValuation_map hP f]
    exact_mod_cast he
  · change η.v f ≤ 1 at hf
    rw [toFun_eq_normValuation_map hP] at hf
    have hf' : normValuation Ω (P f) ≤ 1 := by exact_mod_cast hf
    obtain ⟨p, hp, hlt⟩ := exists_aeval_lt_one_of_eq_residueTrdeg hAb.2.1 C'.s_eq C'.W (fun i => mem_of_mem_localRing C' _ (C'.W_mem i)) (P f)
      ((hL _).2 ⟨f, rfl⟩) (aeval_le_one (normValuation_algebraMap_le_one hP) _ (fun i => Fin.cases hf' (fun j => le_one_of_mem_localRing C' _ (C'.W_mem j)) i))
    refine ⟨rename (_root_.finSuccEquiv C'.s) p, fun h0 => hp (rename_injective _ (Equiv.injective _) (h0.trans (map_zero _).symm)), ?_⟩
    change η.v (aeval (fun o => Option.elim o f (pullbackWCoords P C')) _) < 1
    rw [toFun_eq_normValuation_map hP, apply_aeval_optionElim hL C', aeval_optionElim_rename_finSuccEquiv]
    exact_mod_cast hlt

theorem isImageChart_pullbackChart [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hP : IsIsometricEmbedding η P) (hL : IsImageField P L) (C' : MonomialChart (normValuation Ω) L) :
    IsImageChart P (pullbackChart hP hL C') C' := by
  refine ⟨?_, rfl, rfl, rfl, fun i => (apply_pullbackXCoords hL C' i).symm, fun i => (apply_pullbackYCoords hL C' i).symm,
    fun i => (apply_pullbackWCoords hL C' i).symm⟩
  ext z
  constructor
  · intro hz
    exact ⟨partialInv P z, partialInv_mem_pullbackSubalgebra hL C' hz, apply_partialInv_of_mem_localRing hL C' hz⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf
end PullbackChart

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem chartOfImageComesFromChart : ChartOfImageComesFromChart k := by
  intro K _ _ Ω _ _ _ _ η P L hP hL hK C'
  exact ⟨PullbackChart.pullbackChart hP hL C', PullbackChart.isChart_pullbackChart hP hL hK C', PullbackChart.isImageChart_pullbackChart hP hL C'⟩
end Desingularization.SemistableReduction.CubeTranslations
