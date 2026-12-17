import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.LevelModels
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.FunctionFieldFormExistence
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup

theorem mem_spec_normalization_of_mem_spec {A R T : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) (hT : T ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization R)) : T ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization A) := by
  have hAR := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR
  obtain ⟨hL, hle, hloc⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hT
  have hBaseLeTarget : R ≤ T := (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize R).trans hle
  refine Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.2 ⟨hL, (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.normalize_mono hAR).trans hle, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hloc x hx
  obtain ⟨s, hs, su, hsa⟩ := Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 ha)
  obtain ⟨t, ht, tu, htb⟩ := Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.exists_mul_isIntegral_of_mem_spec hR (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.1 hb)
  refine ⟨s * a * t, mul_mem (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 hsa) (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _ ht),
    t * b * s, mul_mem (Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 htb) (Desingularization.SemistableReduction.SchemeModels.NormalizedBlowupEqNormalizationBlowup.le_normalize _ hs), ?_, ?_⟩
  · exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hBaseLeTarget tu) hu) (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mono hBaseLeTarget su)
  · rw [show s * a * t = a * (s * t) by ring, show t * b * s = b * (s * t) by ring,
      mul_div_mul_right _ _ (mul_ne_zero su.2.1 tu.2.1)]

end

variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem forAllLargeForms_isChartDefinedOver (L₀ : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (A : Subalgebra g.vE.integer K) (hA : A.FG) : Desingularization.SemistableReduction.LevelSubrings.ForAllLargeForms fun L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K => Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L A := by
  classical
  obtain ⟨s, rfl⟩ := hA
  obtain ⟨L₁, -, h1⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_ge_forall_mem_range_embedding Desingularization.SemistableReduction.LevelSubrings.formsDirected L₀ s
  let s' : Finset L₁.formField := s.attach.image fun x => (h1 x.1 x.2).choose
  have hs' : L₁.incl '' (s' : Set L₁.formField) = (s : Set K) := by
    ext x
    simp only [s', Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      rw [(h1 a ha).choose_spec]; exact ha
    · intro hx
      exact ⟨_, ⟨x, hx, rfl⟩, (h1 x hx).choose_spec⟩
  have h2 := (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.adjoin_finset_chart_definedOver kk g K L₁ s').1
  rw [hs'] at h2
  exact ⟨L₁, fun L hL => (Desingularization.SemistableReduction.LevelSubrings.definedOver_mono kk g K L₁ L hL).1 _ h2⟩

theorem exists_isPrime_comap_comapSubalgebraHom_eq (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (B : Subalgebra g.vE.integer K) (hB : Desingularization.SemistableReduction.LevelSubrings.IsChartDefinedOver L B) (P : Ideal (L.comapSubalgebra B)) (hP : P.IsPrime) :
    ∃ Q : Ideal B, Q.IsPrime ∧ Q.comap (L.comapSubalgebraHom B) = P := by
  set I' : Set L.formField := Subtype.val '' (P : Set (L.comapSubalgebra B)) with hI'
  have hsp : Desingularization.LogRegularModels.spanIn (L.comapSubalgebra B) I' = I' := by
    have : I' = ((Submodule.map (Algebra.linearMap (L.comapSubalgebra B) L.formField) P : Submodule (L.comapSubalgebra B) L.formField) : Set L.formField) := by
      rw [Submodule.map_coe]; rfl
    rw [Desingularization.LogRegularModels.spanIn, this, Submodule.span_eq]
  have hff := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.finiteFieldOfDefinition kk g K L B (Or.inl hB) I' hsp
  have hdis : Disjoint ((P.map (L.comapSubalgebraHom B) : Ideal B) : Set B) (P.primeCompl.map (L.comapSubalgebraHom B) : Submonoid B) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨s, hs, rfl⟩
    have h1 : ((L.comapSubalgebraHom B s : B) : K) ∈ Submodule.map (Algebra.linearMap B K) (Ideal.span (L.comapSubalgebraHom B '' (P : Set (L.comapSubalgebra B)))) :=
      ⟨_, hx, rfl⟩
    rw [Ideal.span, Submodule.map_span] at h1
    have h2 : (s : L.formField) ∈ L.comapSet (L.spanImage B I') := by
      show L.incl (s : L.formField) ∈ (Submodule.span B (L.incl '' I') : Set K)
      have : (Algebra.linearMap B K) '' (L.comapSubalgebraHom B '' (P : Set (L.comapSubalgebra B))) = L.incl '' I' := by
        rw [hI', Set.image_image, Set.image_image]; rfl
      rw [← this]; exact h1
    rw [hff] at h2
    obtain ⟨s', hs', he⟩ := h2
    exact hs (by rwa [← Subtype.ext he])
  obtain ⟨Q, hQ, hle, hQd⟩ := Ideal.exists_le_prime_disjoint _ _ hdis
  refine ⟨Q, hQ, le_antisymm (fun s hs => ?_) (Ideal.map_le_iff_le_comap.1 hle)⟩
  by_contra hsP
  exact Set.disjoint_left.1 hQd hs ⟨s, hsP, rfl⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

theorem normalizationDescendsToLevels : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.NormalizationDescendsToLevels.{u} := by
  intro p _ kk _ _ _ g hR K _ _ A hA hF
  obtain ⟨L₀⟩ : Nonempty (Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) := Desingularization.SemistableReduction.LevelSubrings.existsForm kk g K (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.essFiniteTypeOfFGFractionField kk g K A hA hF)
  obtain ⟨L₁, h⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ForAllLargeForms.and (Desingularization.SemistableReduction.LevelSubrings.formsDirected kk g K).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.forAllLargeForms_isChartDefinedOver L₀ A hA)
    (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.forAllLargeForms_isChartDefinedOver L₀ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) (hR K A hA hF))
  refine ⟨L₁, fun L hL T hT => ?_⟩
  obtain ⟨hcA, hcB⟩ := h L hL
  obtain ⟨R₀, hR₀, hT1, -⟩ := hT
  have hT2 : T ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (L.comapSubalgebra A)) := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.mem_spec_normalization_of_mem_spec hR₀ hT1
  have heq : Desingularization.LogRegularModels.normalization (L.comapSubalgebra A) = L.comapSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) := by
    ext y
    rw [Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff, Desingularization.SemistableReduction.LevelSubrings.normalizationFormEqIntegralClosure kk g K L A hcA hcB y]
  rw [heq] at hT2
  obtain ⟨P, hP, rfl⟩ := hT2
  obtain ⟨Q, hQ, hQP⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.ChartSections.exists_isPrime_comap_comapSubalgebraHom_eq L _ hcB P hP
  exact ⟨Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt _ Q, ⟨Q, hQ, rfl⟩, by rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.comapSubalgebra_localizationAt_eq_localizationAt_comap L hcB hQ, hQP]⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
