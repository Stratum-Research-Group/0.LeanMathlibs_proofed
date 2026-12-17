import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.SecondExtensionNearScaledPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GoodOpenLocus.GaussVariableRatio
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem secondExtensionAtScaledPoint_mem_closure [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (Y : PushedValuationData X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (L : IntermediateField k Ω) (hKL : K ≤ L) (huL : Y.u ∈ L) (hwL : ∀ i, w i ∈ L) (b : chartSubring X.C₁) :
    SurfaceSubstitution.secondExtensionAtScaledPoint Y w b ∈ closure (L : Set Ω) := by
  have hf := (X.h₂ true).hf b (SurfaceSubstitution.liftToSecondChart X b) rfl
  rw [PushedEmbedding.extendedMaximalIdeal_eq_map_C] at hf
  obtain ⟨cc, hc1, hc2⟩ := henselianIsRestrictedPowerSeries (chartSubring X.C₂) (PushedEmbedding.valuationLtOneIdeal X.C₂) Ω X.e _ _ hf
  obtain ⟨-, -, hs⟩ := hc2 _ (PushedEmbedding.isAdmissiblePoint_restrictPoint X.C₂)
  have h := hs _ (norm_secondScale_mul_div_radiusVar_le_one Y w hw)
  let S : Subfield Ω := L.toSubfield.topologicalClosure
  have hSc : IsClosed (S : Set Ω) := isClosed_closure
  have hcc : ∀ d, cc (restrictPoint K.val (chartSubring X.C₂)) d ∈ S := fun d => by
    have := (hL K X.C₂ (chartSubring X.C₂) (PushedEmbedding.valuationLtOneIdeal X.C₂) (fun π => cc π d) _ (restrictPoint K.val (chartSubring X.C₂))
      (hc1 _) (fun z => PushedEmbedding.mem_localHenselization_of_mem_ring X.C₂ (PushedEmbedding.coe_chartSubring_mem_ring X.C₂ z)) (fun z hz => PushedEmbedding.norm_lt_one_of_mem_valuationLtOneIdeal X.C₂ z hz)).1
    exact closure_mono (fun x hx => hKL hx) (PushedEmbedding.localHenselization_subset_closure X.C₂ this)
  have hσ : ∀ i, ((X.ν₂ : K) : Ω) * (w i / Y.u) ∈ L := fun i =>
    mul_mem (hKL (X.ν₂ : K).2) (div_mem (hwL i) huL)
  have hmem : ∀ s : Finset (Fin X.e →₀ ℕ), (∑ d ∈ s, cc (restrictPoint K.val (chartSubring X.C₂)) d *
      ∏ i, (((X.ν₂ : K) : Ω) * (w i / Y.u)) ^ d i) ∈ S := fun s =>
    Subfield.sum_mem _ fun d _ => Subfield.mul_mem _ (hcc d)
      (Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (subset_closure (hσ i)) _)
  show SurfaceSubstitution.secondExtensionAtScaledPoint Y w b ∈ S
  exact hSc.mem_of_tendsto h (Eventually.of_forall hmem)

theorem apply_mem_closure_of_eq_secondExtensionAtScaledPoint [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (Y : PushedValuationData X) (w : Fin X.e → Ω) (hw : ∀ i, ‖w i‖ ≤ 1)
    (L : IntermediateField k Ω) (hKL : K ≤ L) (huL : Y.u ∈ L) (hwL : ∀ i, w i ∈ L) (θ₁ : K →ₐ[k] Ω)
    (hθ : ∀ b : chartSubring X.C₁, θ₁ (b : K) = SurfaceSubstitution.secondExtensionAtScaledPoint Y w b) (x : K) : θ₁ x ∈ closure (L : Set Ω) := by
  have := PushedEmbedding.isFractionRing_chartSubring X.C₁
  obtain ⟨g, h, -, rfl⟩ := IsFractionRing.div_surjective (A := chartSubring X.C₁) x
  let S : Subfield Ω := L.toSubfield.topologicalClosure
  show θ₁ (algebraMap _ K g / algebraMap _ K h) ∈ S
  rw [map_div₀]
  have h1 := secondExtensionAtScaledPoint_mem_closure hL Y w hw L hKL huL hwL g
  rw [← hθ g] at h1
  have h2 := secondExtensionAtScaledPoint_mem_closure hL Y w hw L hKL huL hwL h
  rw [← hθ h] at h2
  exact Subfield.div_mem _ h1 h2

theorem apply_mem_closure_of_isSpecialization [CompleteSpace Ω] (hL : HenselianFunctionValuesMemHenselization k Ω)
    {Z : LaterGaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinParams (adjoinParams K ![Y.u]) Z.b →ₐ[k] Ω} (h : IsSpecialization Z j c ϑ) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) :
    ϑ f ∈ closure ((adjoinParams (adjoinParams K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  have hKL : K ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b := (le_sup_left : K ≤ adjoinParams K ![Y.u]).trans le_sup_left
  have huL : Y.u ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
    (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (PushedEmbedding.mem_adjoinParams K ![Y.u] 0)
  have hbL : Z.b j ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
    (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)
  have hwL : ∀ i, evalConstantsAtRatio Z j c i ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := fun i =>
    Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel.LocalHenselizationPoints.aeval_mem_of_norm_coeff_le_one ((adjoinParams (adjoinParams K ![Y.u]) Z.b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
      (show Z.b j / Y.u ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b from div_mem hbL huL) (c i) (h.1 i)
  have hw : ∀ i, ‖evalConstantsAtRatio Z j c i‖ ≤ 1 := norm_evalConstantsAtRatio_le_one Z hj c h.1
  let θ₁ : K →ₐ[k] Ω := ϑ.comp (IntermediateField.inclusion hKL)
  have hθ : ∀ b : chartSubring X.C₁, θ₁ (b : K) = SurfaceSubstitution.secondExtensionAtScaledPoint Y (evalConstantsAtRatio Z j c) b := fun b => apply_eq_secondExtensionAtScaledPoint_of_isSpecialization h b _ rfl
  let S : Subfield Ω := (adjoinParams (adjoinParams K ![Y.u]) Z.b).toSubfield.topologicalClosure
  have hkS : ∀ x : k, algebraMap k Ω x ∈ S := fun x =>
    subset_closure ((adjoinParams (adjoinParams K ![Y.u]) Z.b).algebraMap_mem x)
  let S' : IntermediateField k Ω := S.toIntermediateField hkS
  let T : IntermediateField k (adjoinParams (adjoinParams K ![Y.u]) Z.b) := S'.comap ϑ
  have hle : adjoinParams (adjoinParams K ![Y.u]) Z.b ≤ T.map (adjoinParams (adjoinParams K ![Y.u]) Z.b).val := by
    refine sup_le (sup_le (fun x hx => ?_) ?_) ?_
    · refine ⟨⟨x, hKL hx⟩, ?_, rfl⟩
      show θ₁ ⟨x, hx⟩ ∈ S
      exact apply_mem_closure_of_eq_secondExtensionAtScaledPoint hL Y _ hw _ hKL huL hwL θ₁ hθ ⟨x, hx⟩
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      refine ⟨⟨Y.u, huL⟩, ?_, by simp⟩
      show ϑ ⟨Y.u, huL⟩ ∈ S
      rw [h.2.2.2 0 ⟨Y.u, huL⟩ (by simp [BallDynamics.allVars])]
      exact subset_closure huL
    · rw [adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hb : Z.b i ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b :=
        (le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)
      refine ⟨⟨Z.b i, hb⟩, ?_, rfl⟩
      show ϑ ⟨Z.b i, hb⟩ ∈ S
      rw [h.2.2.2 i.succ ⟨Z.b i, hb⟩ (by simp [BallDynamics.allVars])]
      exact subset_closure hb
  obtain ⟨z, hz, hzf⟩ := hle f.2
  have hzf' : z = f := Subtype.ext hzf
  subst hzf'
  exact hz

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound
