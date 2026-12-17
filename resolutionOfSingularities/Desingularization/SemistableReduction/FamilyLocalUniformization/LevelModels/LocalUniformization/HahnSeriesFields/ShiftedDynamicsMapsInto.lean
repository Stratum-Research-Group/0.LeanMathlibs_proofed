import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AdmissiblePointsInBall
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.CenteredPointLyingOverTheta
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingNorms
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.SeparabilityOverCenterLocalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem norm_shiftedParameter_mul_sub_lt_one (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (hc1 : ∀ i n, ‖algebraMap k Ω ((c i).coeff n)‖ ≤ 1) {πu : Ω} (hu : ‖πu - Y.u‖ < ‖Y.u‖) (i : Fin X.e) :
    ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i * πu - (Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i)‖ < 1 := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.shiftedParameter_eq]
  have hu0 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.radiusVar_ne_zero Y
  have e : (Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i) / Y.u * πu - (Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i) =
      (Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i) * ((πu - Y.u) / Y.u) := by
    field_simp
  have hc : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.norm_evalConstantsAtRatio_le_one Z hj c hc1 i
  have h1 : ‖Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ ≤ 1 := by
    have h3 := IsUltrametricDist.norm_add_le_max (Y.s' i) (-(Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i))
    rw [← sub_eq_add_neg, norm_neg] at h3
    exact h3.trans (max_le (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_letterVar Y i).le hc)
  have h2 : ‖(πu - Y.u) / Y.u‖ < 1 := by
    rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 hu0)).2 hu
  rw [e, norm_mul]
  calc ‖Y.s' i - Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c i‖ * ‖(πu - Y.u) / Y.u‖ ≤ 1 * ‖(πu - Y.u) / Y.u‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact h2

theorem isCentredPoint_secondChart_val (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a) X.C₂.x (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val := by
  refine ⟨fun f => ⟨?_, fun h => ?_⟩, fun i f hf => ?_⟩
  · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_mem_productChartRing X.C₂ hGK f
  · rw [Subalgebra.coe_val]; exact h
  · rw [Subalgebra.coe_val, hf]

theorem val_comp_inclusion_productChartRing : (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val.comp (Subalgebra.inclusion (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X)) = (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val := by
  ext f
  rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem isRestrictionOfPoint_val (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.IsRestrictionOfPoint X (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a).val :=
  ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.productChartRing_firstChart_le_secondChart X, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a).val, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.isCentredPoint_secondChart_val hGK, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.val_comp_inclusion_productChartRing⟩

theorem extensionEmbedding_mem_chart_of_mem (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) {H₀ : Finset (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)}
    (hH₀ : (Z.R₁.R : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f => Z.Qb f) '' (H₀ : Set _))))
    {h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b} (hh : h ∈ H₀) : Z.Qb h ∈ Z.R₁.R := by
  rw [← SetLike.mem_coe, hH₀]
  exact ⟨Z.Qb h, Algebra.subset_adjoin ⟨h, hh, rfl⟩, 1, one_mem _, by simp, by simp⟩

theorem shiftedDynamicsMapsInto_of_henselianCommutesWithPoint (hGK : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (hSp : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.HenselizationElemIsHenselianFunction k Ω) (hGH : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsHomOfHenselianFunctions k Ω)
    (hEnv : Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.ExistsIntegrallyClosedLocalRingOfPoint (X := X) (Y := Y)) (hGzA : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.HenselianCommutesWithPoint (X := X) (Y := Y)) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.ShiftedDynamicsMapsInto (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hC
  have hC' := hC
  obtain ⟨-, hΘ, -, -, -, -, -, hb1, -, -, hB, hCS, hAC, hAK, -, ⟨g, hg⟩, -, hGQd, hH₀⟩ := hC'
  haveI := hCS; haveI := hAC; haveI := hAK
  have hRd1 : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c), ‖f‖ ≤ 1 := fun f hf =>
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_le_one_of_mem_productChartRing Z.R₁ hGQd ⟨f, hf⟩
  let T : Finset Ω := H₀.image (fun f => Z.Qb f) ∪ Finset.univ.image Z.R₁.x
  have hTR : ∀ t ∈ T, t ∈ Z.R₁.R := by
    intro t ht
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbedding_mem_chart_of_mem Z hH₀ hf
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact (Z.R₁.x_mem j).1
  let W : Finset Ω := T.image g ∪ Finset.univ.image (fun j => g (Z.R₁.x j) / Z.R₁.x j)
  have hWl : ∀ z ∈ W, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact (hg.2.2.2.1 t (hTR t ht)).1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
      exact hg.2.2.2.2 j
  have hsp : ∀ z : Ω, ∃ (U : Finset Ω) (z₀ : Ω), z ∈ W → (z₀ ∈ U ∧
      (↑U : Set Ω) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c)) ∧ ‖z - z₀‖ < 1 ∧
      ∀ (A : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (_ : (↑U : Set Ω) ⊆ A) (hz : z₀ ∈ A), (∀ f ∈ A, ‖f‖ ≤ 1) →
        (∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A) →
        ∃ F : (A →+* Ω) → Ω, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ⟨z₀, hz⟩ ∧ F (A.val : A →+* Ω) = z) := by
    intro z
    by_cases hz : z ∈ W
    · obtain ⟨U, z₀, h1, h2, h3, h4⟩ := hSp _ hRd1 z (hWl z hz)
      exact ⟨U, z₀, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨∅, 0, fun h => absurd h hz⟩
  choose Uf zf hUf using hsp
  obtain ⟨A₂, hA₂aff, hA₂⟩ := X.C₂.aff
  obtain ⟨G₂, hG₂⟩ := hA₂aff.1
  obtain ⟨G₁, hG₁⟩ := Z.hA₁.1.1
  let U : Finset Ω := W.biUnion Uf ∪ Finset.univ.image (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z) ∪ G₂.image (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero Z) ∪ {Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u} ∪
    Finset.univ.image Z.R₁.x
  have hG₂C : ∀ x ∈ G₂, x ∈ X.C₂.R := by
    intro x hx
    show x ∈ (X.C₂.R : Set Ω); rw [hA₂]
    exact ⟨x, hG₂ ▸ Algebra.subset_adjoin hx, 1, one_mem _, by simp, by simp⟩
  have hU : (↑U : Set Ω) ⊆ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) := by
    intro x hx
    simp only [U, Finset.coe_union, Finset.coe_biUnion, Finset.coe_image, Finset.coe_singleton,
      Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_singleton_iff, Finset.mem_coe] at hx
    rcases hx with ((((⟨t, ht, hx⟩ | ⟨i, -, rfl⟩) | ⟨y, hy, rfl⟩) | rfl) | ⟨j, -, rfl⟩)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.localizationAtCenter_subset_centerSubalgebra _ ((hUf t ht).2.1 hx)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.productChartRing_le_append_shiftVar Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i)
    · rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero_eq Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C y hy))]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.extensionEmbedding_mem_chart_ring Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondChart_ring_le_thirdChart_ring X (hG₂C y hy)))
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.secondScale_div_distinguishedVar_mem_chart Z)
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.chart_ring_le_productChartRing_append Z (Z.R₁.x_mem j).1
  obtain ⟨H1, hH1⟩ := hEnv Z j hj D H₀ hC U hU
  obtain ⟨H2, hH2⟩ := hGzA Z j hj D H₀ hC
  obtain ⟨H3, hH3⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_sub_radiusVar_lt_of_isInUnitBall Z j D H₀ hC
  obtain ⟨H4, hH4⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_sub_boundaryCoord_lt_of_isInUnitBall Z j D H₀ hC
  refine ⟨H1 ∪ H2 ∪ H3 ∪ H4, fun c ϑ C' S hG hn => ?_⟩
  obtain ⟨A, ψ, hAle, hIC, hUA, hdA, -, hψU, hinv, hAdm, hψQb', hψd, hχex⟩ :=
    hH1 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have A2 := hH2 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have U3 := hH3 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  have X4 := hH4 c ϑ C' S hG (fun h hh => hn h (by simp [hh]))
  intro hϑS π hπ P P₀ hP hP₀ hR2 hR2₀ hP₀a
  have hG' := hG
  obtain ⟨hTh, -, -, -, hvS', -, -, hS⟩ := hG'
  have hvS : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ S := fun i => by rw [← SetLike.mem_coe, hS]; exact hvS' i
  have hRS : ∀ f ∈ C'.R, f ∈ S := fun f hf => by rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_localHenselization_of_mem _ _ f hf
  have hψQb : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (f' : A), (f' : Ω) = Z.Qb f → ψ f' = ϑ f :=
    fun f f' h => (hψQb' f f' h).1
  have hid : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IsPointOver Z ϑ S S.val (D.Θ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.specializedParam Z j c (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z)) :=
    A2 hϑS (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint Z) S.val (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.IdentityPoint.isInUnitBall_val C' S) (fun f z h => by simpa [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint] using h)
      (fun i f h => by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint, h]) (fun i z h => by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.identityPoint, h]) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.isRestrictionOfPoint_val hGK)
  obtain ⟨π₁, hπ₁, ho₁⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_isCentredPoint_liesOver_theta Z j hj D H₀ hC c hTh.1 ϑ S hϑS hvS hid P₀ hP₀ hR2₀ hP₀a
  rw [hΘ] at ho₁
  have hPu0 : P.2 0 = π ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, hvS 0⟩ := hP.2.2 0 _ rfl
  have hu : ‖P.2 0 - Y.u‖ < ‖Y.u‖ := by rw [hPu0]; exact U3 π hπ ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, hvS 0⟩ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero Z)
  let d' : Fin (N + X.e) → Ω := Fin.append (fun i => P.1 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩)
    (fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i * P.2 0)
  have hd' : ∀ i, ‖d' i - Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues Y (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.evalConstantsAtRatio Z j c) i‖ < 1 := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [d', Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues, Fin.append_left]
      exact hP.2.1 i _ rfl
    · simp only [d', Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.shiftedParamValues, Fin.append_right]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.norm_shiftedParameter_mul_sub_lt_one Z hj c hTh.1 hu i
  obtain ⟨χ, hχψ, hχQb, hχd⟩ := hχex π hπ d' hd'
  have hχa : ∀ i (f' : A), (f' : Ω) = a i → χ f' = P.1 ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing X.C₁ i⟩ := fun i f' hf' => by
    rw [hχd (Fin.castAdd X.e i) f' (by rw [Fin.append_left]; exact hf')]
    simp only [d', Fin.append_left]
  have hχc : ∀ i (f' : A), (f' : Ω) = Y.c i → χ f' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.shiftedParameter Z j c i * P.2 0 := fun i f' hf' => by
    rw [hχd (Fin.natAdd N i) f' (by rw [Fin.append_right]; exact hf')]
    simp only [d', Fin.append_right]
  have hA1 : ∀ f ∈ A, ‖f‖ ≤ 1 := fun f hf => hRd1 f (hAle hf)
  have hUinv : ∀ f ∈ U, ‖f‖ = 1 → f⁻¹ ∈ A := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.inv_mem_of_norm_eq_one ψ (Finset.Subset.refl U) hUA hψU hinv
  have hvA : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ A := fun i => hUA (by simp [U])
  have hxA : ∀ j, Z.R₁.x j ∈ A := fun j => hUA (by simp [U])
  have hnuA : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ / Y.u ∈ A := hUA (by simp [U])
  have hR2₀' := hR2₀
  obtain ⟨h12₀, π₂₀, hπ₂₀, hπ₂₀P⟩ := hR2₀'
  have hR2' := hR2
  obtain ⟨h12', π₂', hπ₂', hπ₂'P⟩ := hR2'
  have hW : ∀ x ∈ A₂, ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, (f : Ω) = x ∧ Z.Qb f ∈ A :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_extensionEmbedding_mem_of_adjoin_eq Z hG₂ (fun x hx => ⟨⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C x hx)⟩, rfl,
      hUA (by
        rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.extensionEmbeddingOrZero_eq Z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.mem_adjoinParams_of_mem_secondChart Z _ (hG₂C x hx))]
        exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_coe.1 hx)))))⟩)
  have hAR : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.ContainsPushedGenerators Y A := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.containsGenerators_of_isPointOver Z ϑ S hϑS ψ hinv hψQb P₀ hP₀ π₂₀ hπ₂₀ hπ₂₀P hA₂ hW hnuA
    (fun i => by simpa using hdA (Fin.natAdd N i))
  have hWU : ∀ z (hz : z ∈ W), Uf z ⊆ U := fun z hz x hx => by
    simp only [U, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inl (Or.inl (Or.inl (Or.inl ⟨z, hz, hx⟩)))
  have hrepA : ∀ z (hz : z ∈ W), ∃ (hz₀ : zf z ∈ A) (F : (A →+* Ω) → Ω),
      Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ⟨zf z, hz₀⟩ ∧ F (A.val : A →+* Ω) = z := by
    intro z hz
    have hz₀ : zf z ∈ A := hUA (hWU z hz (hUf z hz).1)
    obtain ⟨F, hF⟩ := (hUf z hz).2.2.2 A (fun x hx => hUA (hWU z hz hx)) hz₀ hA1
      (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.inv_mem_of_norm_eq_one ψ (hWU z hz) hUA hψU hinv)
    exact ⟨hz₀, F, hF⟩
  have hTrep : ∀ t ∈ (T : Set Ω), ∃ F, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) F ∧ F (A.val : A →+* Ω) = g t := by
    intro t ht
    obtain ⟨hz, F, hF, e⟩ := hrepA (g t) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
    exact ⟨F, ⟨_, hF⟩, e⟩
  have hxj : ∀ j, ∃ (hx : Z.R₁.x j ∈ A) (w : Ω) (W' : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
      g (Z.R₁.x j) = Z.R₁.x j * w ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunctionWithResidue (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ShiftedParameters.normLtOneIdeal A) W' ⟨z₀, hz₀⟩ ∧ W' (A.val : A →+* Ω) = w ∧ ‖w - z₀‖ < 1 ∧
      ‖w‖ = 1 ∧ z₀⁻¹ ∈ A ∧ ‖χ ⟨_, hx⟩ - ψ ⟨_, hx⟩‖ < ‖ψ ⟨_, hx⟩‖ := by
    intro j
    have hx0 : Z.R₁.x j ≠ 0 := Z.R₁.valIndep.1 j
    have hwW : g (Z.R₁.x j) / Z.R₁.x j ∈ W :=
      Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩)
    obtain ⟨hz₀, F, hF, hFv⟩ := hrepA _ hwW
    have hw1 : ‖g (Z.R₁.x j) / Z.R₁.x j‖ = 1 := by
      rw [norm_div, hg.1, div_self (norm_ne_zero_iff.2 hx0)]
    have hwz := (hUf _ hwW).2.2.1
    have hz1 : ‖zf (g (Z.R₁.x j) / Z.R₁.x j)‖ = 1 := by
      have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushMapsBall.BallPointExtension.norm_eq_of_norm_sub_lt_norm (x := zf (g (Z.R₁.x j) / Z.R₁.x j)) (y := g (Z.R₁.x j) / Z.R₁.x j)
        (by rw [norm_sub_rev, hw1]; exact hwz)
      rwa [hw1] at this
    have hzi := hUinv _ (hWU _ hwW (hUf _ hwW).1) hz1
    obtain ⟨f, hf⟩ : ∃ f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, Z.Qb f = Z.R₁.x j :=
      AlgHom.mem_fieldRange.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring Z.R₁ (Z.R₁.x_mem j).1)
    obtain ⟨hψx, hϑC⟩ := hψQb' f ⟨_, hxA j⟩ hf.symm
    obtain ⟨-, -, hlt⟩ := X4 π hπ j f hf
    have hχx := hχQb f ⟨_, hxA j⟩ ⟨ϑ f, hRS _ hϑC⟩ hf.symm rfl
    refine ⟨hxA j, _, F, _, hz₀, by rw [mul_div_cancel₀ _ hx0], hF, hFv, hwz, hw1, hzi, ?_⟩
    rw [hχx, hψx]
    exact hlt _ rfl
  obtain ⟨π₁', ho', hsame⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto.exists_liesOver_theta_in_same_ball hB hGH Z hj hg c ϑ hTh S hϑS hvS hA1 hIC hAR hvA hdA ψ hAdm hψQb hψd P₀ hP₀
    π₂₀ hπ₂₀ hπ₂₀P hP₀a π₁ hπ₁ ho₁ π P hP π₂' hπ₂' hπ₂'P χ hχψ hχQb hχa hχc hu H₀ hH₀ hG₁
    (fun t ht => hTR t ht) hTrep
    (fun h hh => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh))
    (fun j => Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩))
    hxj
  rw [hb1, hΘ]
  exact Or.inr ⟨π₁, π₁', hπ₁, ho₁, ho', hsame⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ShiftedDynamicsInto
