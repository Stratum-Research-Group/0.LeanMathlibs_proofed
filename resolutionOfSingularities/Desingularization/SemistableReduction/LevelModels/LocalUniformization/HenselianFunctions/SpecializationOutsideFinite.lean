import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.UnitTimesMonomialClosure
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ChartCompatibleSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
namespace MemHenselizationPushedChart
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

def uInAdjoin (Z : LaterGaussExtension Y) : adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  ⟨Y.u, (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
    ((le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))⟩

theorem uInAdjoin_ne_zero (Z : LaterGaussExtension Y) : uInAdjoin Z ≠ 0 := fun h => distinguishedVar_ne_zero Y (congrArg Subtype.val h)

theorem apply_uInAdjoin_of_isSpecialization {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialization Z j c ϑ) : ϑ (uInAdjoin Z) = Y.u := hϑ.2.2.2 0 (uInAdjoin Z) rfl

def bInAdjoin (Z : LaterGaussExtension Y) (j : Fin Z.m) : adjoinParams (adjoinParams K ![Y.u]) Z.b :=
  ⟨Z.b j, (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b)
    (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)⟩

noncomputable def bDivU (Z : LaterGaussExtension Y) (j : Fin Z.m) : adjoinParams (adjoinParams K ![Y.u]) Z.b := bInAdjoin Z j / uInAdjoin Z

theorem apply_bDivU_of_isSpecialization {Z : LaterGaussExtension Y} {j : Fin Z.m} {c : Fin X.e → Polynomial k} {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω}
    (hϑ : IsSpecialization Z j c ϑ) : ϑ (bDivU Z j) = Z.b j / Y.u := by
  rw [bDivU, map_div₀, apply_uInAdjoin_of_isSpecialization hϑ, hϑ.2.2.2 j.succ (bInAdjoin Z j) rfl]; rfl

theorem extensionEmbedding_uInAdjoin (Z : LaterGaussExtension Y) : Z.Qb (uInAdjoin Z) = Y.u :=
  Z.Qb_Q ⟨Y.u, (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
    (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)⟩ (uInAdjoin Z) rfl |>.trans (Y.Q_u _ rfl)

theorem extensionEmbedding_bDivU_mem (Z : LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) : Z.Qb (bDivU Z j) ∈ Z.R₁.R := by
  rw [bDivU, map_div₀, extensionEmbedding_uInAdjoin, Z.Qb_b j (bInAdjoin Z j) rfl]
  exact gaussVar_div_var_mem_ring_of_isMonomial Z hj Z.R₁ Z.mono.1 (Z.mono.2 j)

theorem thirdScale_ne_zero : ((X.ν₃ : K) : Ω) ≠ 0 := by
  exact (X.h₃ true).mono.ne_zero

noncomputable def nuThreeDivU (Z : LaterGaussExtension Y) : adjoinParams (adjoinParams K ![Y.u]) Z.b := toAdjoinField Z (X.ν₃ : K) / uInAdjoin Z
noncomputable def nuTwoDivU (Z : LaterGaussExtension Y) : adjoinParams (adjoinParams K ![Y.u]) Z.b := toAdjoinField Z (X.ν₂ : K) / uInAdjoin Z

theorem mem_ring_of_isGroundMaximalIdealMultiple {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {ψ : Ω} (h : C.IsGroundMaximalIdealMultiple ψ) : ψ ∈ C.R := by
  obtain ⟨ϖ, h1, g, hg, rfl⟩ := h
  exact mul_mem (ValuationLeOneSubalgebra.algebraMap_mem_of_valuation_le_one C.R h1.le) hg

theorem extensionEmbedding_nuThreeDivU_mem (Z : LaterGaussExtension Y) : Z.Qb (nuThreeDivU Z) ∈ Z.R₁.R := mem_ring_of_isGroundMaximalIdealMultiple _ (Z.nu (nuThreeDivU Z) rfl)

theorem extensionEmbedding_nuTwoDivU_mem (Z : LaterGaussExtension Y) : Z.Qb (nuTwoDivU Z) ∈ Z.R₁.R := by
  have h3 : toAdjoinField Z (X.ν₃ : K) ≠ 0 := fun h => thirdScale_ne_zero (X := X) (congrArg Subtype.val h)
  have e : nuTwoDivU Z = toAdjoinField Z (X.ν₂ : K) / toAdjoinField Z (X.ν₃ : K) * nuThreeDivU Z := by
    simp only [nuTwoDivU, nuThreeDivU]; field_simp
  rw [e, map_mul]
  refine mul_mem ?_ (extensionEmbedding_nuThreeDivU_mem Z)
  exact (Z.above _ X.ratio.1).1

noncomputable def chartTwoCoordInAdjoin (Z : LaterGaussExtension Y) (i : Fin X.C₂.r) : adjoinParams (adjoinParams K ![Y.u]) Z.b := toAdjoinField Z ⟨X.C₂.x i, secondChart_boundaryCoord_mem i⟩

theorem secondChart_boundaryCoord_mem_thirdChart (i : Fin X.C₂.r) : X.C₂.x i ∈ X.C₃.R := (X.h₃ true).le.1.1 (X.C₂.x_mem i).1

theorem isMonomial_extensionEmbedding_chartTwoCoordInAdjoin (Z : LaterGaussExtension Y) (i : Fin X.C₂.r) : Z.R₁.IsMonomial (Z.Qb (chartTwoCoordInAdjoin Z i)) :=
  (Z.above (chartTwoCoordInAdjoin Z i) (secondChart_boundaryCoord_mem_thirdChart i)).2.2 ((X.h₃ true).le.2 i)

theorem norm_apply_eq_norm_boundaryCoord_of_isSpecialization (hB : IsLargeExtension k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialization Z j c ϑ) (i : Fin X.C₂.r) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = X.C₂.x i) : ‖ϑ f‖ = ‖X.C₂.x i‖ := by
  haveI := hc; haveI := hΩ
  let b3 : chartSubring X.C₃ := ⟨⟨X.C₂.x i, secondChart_boundaryCoord_mem i⟩, secondChart_boundaryCoord_mem_thirdChart i⟩
  let b' : chartSubring X.C₄ := ⟨b3, X.h₄.le.1.1 b3.2⟩
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b3 b' rfl ((X.h₃ true).le.2 i)
  have eth := specialization_apply_eq_fourthExtension hB hc hΩ hk hj hϑ b3 f hf
  have h2 := (henselianFunction_properties.2.1 (MvPolynomial (Fin X.e) (chartSubring X.C₄)) Ω
    (extendedMaximalIdeal (restrictValuation (normValuation Ω) K) (chartSubring X.C₄) X.e)).2.2.2.2.1 _ _ hy (pointChartFourOfVec Y (evalConstantsAtRatio Z j c)) (isAdmissiblePoint_pointChartFourOfVec (norm_evalConstantsAtRatio_le_one Z hj c hϑ.1))
  rw [map_one] at h2
  have hy1 : ‖y (pointChartFourOfVec Y (evalConstantsAtRatio Z j c))‖ = 1 := norm_eq_one_of_norm_sub_lt_one norm_one h2.1
  have e : pointChartFourOfVec Y (evalConstantsAtRatio Z j c) (MvPolynomial.C b') = X.C₂.x i := by
    simp only [pointChartFourOfVec, evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [eth, hT _ (isAdmissiblePoint_pointChartFourOfVec (norm_evalConstantsAtRatio_le_one Z hj c hϑ.1)), e, norm_mul, hy1, mul_one]

theorem specializationPropertiesOutsideFinite_of_isGaussTuple (hInverseAfterExtension : InverseAfterExtensionEq (X := X)) (hV : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    PushMapsBall.BallPointExtension.AlmostAllSpecializationsChartCompatible (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hc, hΩ, hk, -, -, -, -, hG0⟩ := hC
  have hG : GeneratesChartRing Z H₀ := hG0
  obtain ⟨H1, hH1⟩ := exists_finset_map_mem_ring_of_thirdChart hB hc hΩ hk hj hG
  obtain ⟨H2, hH2⟩ := exists_finset_isMonomial_map hG (chartTwoCoordInAdjoin Z) (isMonomial_extensionEmbedding_chartTwoCoordInAdjoin Z)
  obtain ⟨H3, hH3⟩ := exists_finset_map_mem_ring_and_norm_eq_of_family hG ![nuThreeDivU Z, nuTwoDivU Z, bDivU Z j] (fun l => by
    fin_cases l
    · exact extensionEmbedding_nuThreeDivU_mem Z
    · exact extensionEmbedding_nuTwoDivU_mem Z
    · exact extensionEmbedding_bDivU_mem Z hj)
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ C' S hGd hK => ?_⟩
  obtain ⟨hϑ, hR, hX, -, -, -, -, -⟩ := hGd
  have hK1 : PreservesNormsOn Z H1 ϑ := fun h hh => hK h (by simp [hh])
  have hK2 : PreservesNormsOn Z H2 ϑ := fun h hh => hK h (by simp [hh])
  have hPreservesNormsH3 : PreservesNormsOn Z H3 ϑ := fun h hh => hK h (by simp [hh])
  have hChartImageMem := hH1 c ϑ hϑ hK1 C' hR
  have h3u : ϑ (nuThreeDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 0).1
  have h2u : ϑ (nuTwoDivU Z) ∈ C'.R := (hH3 ϑ hPreservesNormsH3 C' hR 1).1
  have hom : Z.b j / Y.u ∈ C'.R := by rw [← apply_bDivU_of_isSpecialization hϑ]; exact (hH3 ϑ hPreservesNormsH3 C' hR 2).1
  have hcA : ∀ i, evalConstantsAtRatio Z j c i ∈ C'.R := fun i => Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.aeval_mem_of_norm_coeff_le_one C'.R hom (c i) (hϑ.1 i)
  obtain ⟨Sh, hSh, hRS, -, -⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C'
  have hSl : ∀ x, x ∈ Sh → x ∈ localHenselization (normValuation Ω) C'.R := fun x hx => by rw [← hSh]; exact hx
  have hu : ϑ (uInAdjoin Z) = Y.u := apply_uInAdjoin_of_isSpecialization hϑ
  have e3 : ϑ (toAdjoinField Z (X.ν₃ : K)) = ϑ (nuThreeDivU Z) * Y.u := by
    have hm : toAdjoinField Z (X.ν₃ : K) = nuThreeDivU Z * uInAdjoin Z := by simp only [nuThreeDivU]; rw [div_mul_cancel₀ _ (uInAdjoin_ne_zero Z)]
    rw [hm, map_mul, hu]
  have e2 : ϑ (toAdjoinField Z (X.ν₂ : K)) = ϑ (nuTwoDivU Z) * Y.u := by
    have hm : toAdjoinField Z (X.ν₂ : K) = nuTwoDivU Z * uInAdjoin Z := by simp only [nuTwoDivU]; rw [div_mul_cancel₀ _ (uInAdjoin_ne_zero Z)]
    rw [hm, map_mul, hu]
  have hNu : ∀ i, ϑ (toAdjoinField Z (X.ν₃ : K)) * paramDivUOfVec Y (evalConstantsAtRatio Z j c) i ∈ C'.R := fun i => by
    have e : ϑ (toAdjoinField Z (X.ν₃ : K)) * paramDivUOfVec Y (evalConstantsAtRatio Z j c) i = ϑ (nuThreeDivU Z) * evalConstantsAtRatio Z j c i := by
      rw [e3, paramDivUOfVec]; field_simp [distinguishedVar_ne_zero Y]
    rw [e]; exact mul_mem h3u (hcA i)
  have hT3 := secondChart_localHenselization_of_isSpecialization hB hc hΩ hk hInverseAfterExtension hV hGa hj hϑ hChartImageMem hNu
  refine ⟨?_, fun f hf => ?_, fun i f hf => ?_⟩
  · obtain ⟨y, hy, -, hyv⟩ := hT3.2.1 X.ν₂ (X.h₂ true).mono
    have e : ((X.ν₂ : K) : Ω) / Y.u = ϑ (nuTwoDivU Z) * y := by
      rw [hyv, e2]; field_simp [distinguishedVar_ne_zero Y]
    rw [e]
    have hy' : y ∈ Sh := by rw [← SetLike.mem_coe, hSh]; exact hy
    exact hSl _ (mul_mem (hRS h2u) hy')
  · let b3 : chartSubring X.C₃ := ⟨⟨f, mem_of_mem_ring X.C₂ hf⟩, (X.h₃ true).le.1.1 hf⟩
    refine ⟨hSl _ (hRS (hChartImageMem b3 f rfl)), ?_⟩
    rw [specialization_apply_eq_fourthExtension hB hc hΩ hk hj hϑ b3 f rfl]
    exact (norm_fourthExtension_evalConstantsAtRatio_sub_lt_one (Y := Y) hc hΩ hj c hϑ.1 b3).1
  · refine ⟨norm_apply_eq_norm_boundaryCoord_of_isSpecialization hB hc hΩ hk hj hϑ i f hf, ?_⟩
    obtain ⟨γ, ε, e, hγ, hε, hε1, hεe⟩ := hH2 ϑ hK2 C' hR hX i
    have hf' : f = chartTwoCoordInAdjoin Z i := Subtype.ext hf
    have hne : algebraMap k Ω γ * ∏ l, C'.x l ^ e l ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hγ)
      (Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (C'.valIndep.1 l)))
    have hq : ϑ f / (algebraMap k Ω γ * ∏ l, C'.x l ^ e l) = ε := by
      rw [hf', hεe, mul_right_comm, mul_div_cancel_left₀ _ hne]
    exact ⟨γ, hγ, e, by rw [hq]; exact hSl _ (hRS hε), by rw [hq]; exact hε1⟩

end MemHenselizationPushedChart
end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
