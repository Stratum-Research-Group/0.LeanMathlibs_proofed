import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.UnitTimesMonomial
import Desingularization.SemistableReduction.StableCharts.SpecializationRespectsChart
import Desingularization.SemistableReduction.GoodOpenLoci.SpecializedParameter
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
namespace ProductChartMemLocalHenselization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

def uElem (Z : LaterGaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    ((le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩

theorem uElem_ne_zero (Z : LaterGaussExtension Y) : uElem Z ≠ 0 := fun h => parameter_ne_zero Y (congrArg Subtype.val h)

theorem apply_uElem {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecializationMap Z j c ϑ) : ϑ (uElem Z) = Y.u := hϑ.2 0 (uElem Z) rfl

def bElem (Z : LaterGaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨Z.b j, (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩

noncomputable def bDivU (Z : LaterGaussExtension Y) (j : Fin Z.m) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := bElem Z j / uElem Z

theorem apply_bDivU {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecializationMap Z j c ϑ) : ϑ (bDivU Z j) = Z.b j / Y.u := by
  rw [bDivU, map_div₀, apply_uElem hϑ, hϑ.2 j.succ (bElem Z j) rfl]; rfl

theorem extendedEmbedding_uElem (Z : LaterGaussExtension Y) : Z.Qb (uElem Z) = Y.u :=
  Z.Qb_Q ⟨Y.u, (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)⟩ (uElem Z) rfl |>.trans (Y.Q_u _ rfl)

theorem extendedEmbedding_bDivU_mem_chart (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : Z.Qb (bDivU Z j) ∈ Z.R₁.R := by
  rw [bDivU, map_div₀, extendedEmbedding_uElem, Z.Qb_b j (bElem Z j) rfl]
  exact div_parameter_mem_localRing Z hj Z.R₁ Z.mono.1 (Z.mono.2 j)

theorem thirdNormalizer_ne_zero : ((X.ν₃ : K) : Ω) ≠ 0 := by
  obtain ⟨e, -, he1, α, hα⟩ := (X.h₃ true).mono
  rw [hα]
  refine mul_ne_zero (fun h => ?_) (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (X.C₃.valIndep.1 l))
  rw [h, map_zero] at he1; exact zero_ne_one he1

noncomputable def nuThreeDivU (Z : LaterGaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBase Z (X.ν₃ : K) / uElem Z
noncomputable def nuTwoDivU (Z : LaterGaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBase Z (X.ν₂ : K) / uElem Z

theorem mem_localRing_of_isMultipleOfFullMonomial {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : ψ ∈ C.R := by
  have hne : ∏ i, C.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C.valIndep.1 i)
  have e : ψ = (ψ / ∏ i, C.x i) * ∏ i, C.x i := (div_mul_cancel₀ ψ hne).symm
  rw [e]; exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem extendedEmbedding_nuThreeDivU_mem_chart (Z : LaterGaussExtension Y) : Z.Qb (nuThreeDivU Z) ∈ Z.R₁.R := mem_localRing_of_isMultipleOfFullMonomial _ (Z.nu (nuThreeDivU Z) rfl)

theorem extendedEmbedding_nuTwoDivU_mem_chart (Z : LaterGaussExtension Y) : Z.Qb (nuTwoDivU Z) ∈ Z.R₁.R := by
  have h3 : ofBase Z (X.ν₃ : K) ≠ 0 := fun h => thirdNormalizer_ne_zero (X := X) (congrArg Subtype.val h)
  have e : nuTwoDivU Z = ofBase Z (X.ν₂ : K) / ofBase Z (X.ν₃ : K) * nuThreeDivU Z := by
    simp only [nuTwoDivU, nuThreeDivU]; field_simp
  rw [e, map_mul]
  refine mul_mem ?_ (extendedEmbedding_nuThreeDivU_mem_chart Z)
  exact (Z.above _ X.ratio.1).1

noncomputable def secondChartVarElem (Z : LaterGaussExtension Y) (i : Fin X.C₂.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ofBase Z ⟨X.C₂.x i, secondChart_monomialCoordinates_mem i⟩

theorem secondChart_monomialCoordinates_mem_thirdChart (i : Fin X.C₂.r) : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 (X.C₂.x_mem i).1

theorem isMonomial_extendedEmbedding_secondChartVarElem (Z : LaterGaussExtension Y) (i : Fin X.C₂.r) : Z.R₁.IsMonomial (Z.Qb (secondChartVarElem Z i)) :=
  (Z.above (secondChartVarElem Z i) (secondChart_monomialCoordinates_mem_thirdChart i)).2.2 ((X.h₃ true).le.2 i)

theorem norm_apply_eq_norm_secondChart_monomialCoordinates (hB : LargeField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecializationMap Z j c ϑ) (i : Fin X.C₂.r) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = X.C₂.x i) : ‖ϑ f‖ = ‖X.C₂.x i‖ := by
  haveI := hc; haveI := hΩ
  let b3 : chartSubring X.C₃ := ⟨⟨X.C₂.x i, secondChart_monomialCoordinates_mem i⟩, secondChart_monomialCoordinates_mem_thirdChart i⟩
  let b' : chartSubring X.C₄ := ⟨b3, X.h₄.le.1.1 b3.2⟩
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b3 b' rfl ((X.h₃ true).le.2 i)
  have eth := specializationMap_apply_eq_fourthExtensionMap hB hc hΩ hk hj hϑ b3 f hf
  have h2 := (Desingularization.HenselianFunctions.henselian_function_axioms.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (chartSubring X.C₄) X.e)).2.2.2.2.1 _ _ hy (fourthChartPointOfElems Y (polynomialConstants Z j c)) (isAdmissible_maximalIdealMvPolynomial_fourthChartPointOfElems (norm_polynomialConstants_le_one hB Z hj c))
  rw [map_one] at h2
  have hy1 : ‖y (fourthChartPointOfElems Y (polynomialConstants Z j c))‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one h2.1
  have e : fourthChartPointOfElems Y (polynomialConstants Z j c) (MvPolynomial.C b') = X.C₂.x i := by
    simp only [fourthChartPointOfElems, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [eth, hT _ (isAdmissible_maximalIdealMvPolynomial_fourthChartPointOfElems (norm_polynomialConstants_le_one hB Z hj c)), e, norm_mul, hy1, mul_one]

theorem thetaChart_generically_of_towerExtensionInverse (hTowerExtensionInverse : TowerExtensionInverse (X := X)) (hV : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    GenericBallPoints.BallPointLevels.GenericSpecializationRespectsChart (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hc, hΩ, hk, -, -, -, -, hG0⟩ := hC
  have hG : GeneratesAffineModel Z H₀ := hG0
  obtain ⟨H1, hH1⟩ := exists_preservesNorms_thirdChart_mem_localRing hB hc hΩ hk hj hG
  obtain ⟨H2, hH2⟩ := exists_preservesNorms_eq_unit_mul_monomial hG (secondChartVarElem Z) (isMonomial_extendedEmbedding_secondChartVarElem Z)
  obtain ⟨H3, hH3⟩ := exists_preservesNorms_forall_mem_localRing hG ![nuThreeDivU Z, nuTwoDivU Z, bDivU Z j] (fun l => by
    fin_cases l
    · exact extendedEmbedding_nuThreeDivU_mem_chart Z
    · exact extendedEmbedding_nuTwoDivU_mem_chart Z
    · exact extendedEmbedding_bDivU_mem_chart Z hj)
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ C' S hGd hK => ?_⟩
  obtain ⟨hϑ, hR, hX, -, -, -, -, -⟩ := hGd
  have hK1 : PreservesNorms Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNorms Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have hPreservesNormsH3 : PreservesNorms Z H3 ϑ := fun h hh => hK h (by simp [hh])
  have hChartImageMem := hH1 c ϑ hϑ hK1 C' hR
  have h3u : ϑ (nuThreeDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 0).1
  have h2u : ϑ (nuTwoDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 1).1
  have hom : Z.b j / Y.u ∈ C'.R := by rw [← apply_bDivU hϑ]; exact (hH3 ϑ hPreservesNormsH3 C' hR 2).1
  have hcA : ∀ i, polynomialConstants Z j c i ∈ C'.R := fun i => Desingularization.SemistableReduction.OneParameterFlows.UnitBallValuation.aeval_mem C'.R hom (c i)
  obtain ⟨Sh, hSh, hRS, -, -⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hSl : ∀ x, x ∈ Sh → x ∈ localHenselization (normValuation Ω) C'.R := fun x hx => by rw [← hSh]; exact hx
  have hu : ϑ (uElem Z) = Y.u := apply_uElem hϑ
  have e3 : ϑ (ofBase Z (X.ν₃ : K)) = ϑ (nuThreeDivU Z) * Y.u := by
    have hm : ofBase Z (X.ν₃ : K) = nuThreeDivU Z * uElem Z := by simp only [nuThreeDivU]; rw [div_mul_cancel₀ _ (uElem_ne_zero Z)]
    rw [hm, map_mul, hu]
  have e2 : ϑ (ofBase Z (X.ν₂ : K)) = ϑ (nuTwoDivU Z) * Y.u := by
    have hm : ofBase Z (X.ν₂ : K) = nuTwoDivU Z * uElem Z := by simp only [nuTwoDivU]; rw [div_mul_cancel₀ _ (uElem_ne_zero Z)]
    rw [hm, map_mul, hu]
  have hNu : ∀ i, ϑ (ofBase Z (X.ν₃ : K)) * elemParam Y (polynomialConstants Z j c) i ∈ C'.R := fun i => by
    have e : ϑ (ofBase Z (X.ν₃ : K)) * elemParam Y (polynomialConstants Z j c) i = ϑ (nuThreeDivU Z) * polynomialConstants Z j c i := by
      rw [e3, elemParam]; field_simp [parameter_ne_zero Y]
    rw [e]; exact mul_mem h3u (hcA i)
  have hT3 := secondChart_mem_localHenselization_of_thirdChart hB hc hΩ hk hTowerExtensionInverse hV hGa hj hϑ hChartImageMem hNu
  refine ⟨?_, fun f hf => ?_, fun i f hf => ?_⟩
  · obtain ⟨y, hy, -, hyv⟩ := hT3.2.1 X.ν₂ (X.h₂ true).mono
    have e : ((X.ν₂ : K) : Ω) / Y.u = ϑ (nuTwoDivU Z) * y := by
      rw [hyv, e2]; field_simp [parameter_ne_zero Y]
    rw [e]
    have hy' : y ∈ Sh := by rw [← SetLike.mem_coe, hSh]; exact hy
    exact hSl _ (mul_mem (hRS h2u) hy')
  · let b3 : chartSubring X.C₃ := ⟨⟨f, mem_of_mem_localRing X.C₂ hf⟩, (X.h₃ true).le.1.1 hf⟩
    refine ⟨hSl _ (hRS (hChartImageMem b3 f rfl)), ?_⟩
    rw [specializationMap_apply_eq_fourthExtensionMap hB hc hΩ hk hj hϑ b3 f rfl]
    exact (norm_fourthExtensionMap_polynomialConstants_sub_lt_one (Y := Y) hB hc hΩ hj c b3).1
  · refine ⟨norm_apply_eq_norm_secondChart_monomialCoordinates hB hc hΩ hk hj hϑ i f hf, ?_⟩
    obtain ⟨ε, e, hε, hε1, hεe⟩ := hH2 ϑ hK2 C' hR hX i
    have hf' : f = secondChartVarElem Z i := Subtype.ext hf
    have hne : ∏ l, C'.x l ^ e l ≠ 0 := Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l))
    refine ⟨e, ?_, ?_⟩
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hSl _ (hRS hε)
    · rw [hf', hεe, mul_div_cancel_right₀ _ hne]; exact hε1

end ProductChartMemLocalHenselization
end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
