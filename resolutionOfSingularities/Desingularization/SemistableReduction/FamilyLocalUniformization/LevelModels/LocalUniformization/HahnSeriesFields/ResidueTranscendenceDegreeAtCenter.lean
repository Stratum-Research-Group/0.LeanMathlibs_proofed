import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HahnSeriesFields.AlgebraicallyIndependentResiduesNearSpecialization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound

theorem residueTrdegAttainedAtCenter {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
    {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X} :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.PushedChart.ResidueTrdegAttainedAtCenter (X := X) (Y := Y) := by
  classical
  intro Z j hj hHyp A₂ C₂' A₂' _ H₀ hGen
  obtain ⟨hB, hC, hAC, hk, -⟩ := hHyp
  have := hC
  have := hAC
  have := hk
  have hg := hB.ground
  have hw : Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.IsAdmissibleBase k Ω (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) := Or.inr hg
  have hLh := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.henselianFunctionValuesMemHenselization_of_isGround (k := k) (Ω := Ω) hg
  have hAbh := Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  have hLe : Algebra.EssFiniteType k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) := by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.Specialization.adjoinParams_variables Z]
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.MonomialRefinement.essFiniteType_sup_adjoin X.C₁.essFiniteType _ (Set.finite_range _)
  obtain ⟨m, F, hResiduesAlgIndep, hm, hQ, hϑ⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.exists_residuesAlgebraicIndependent_near_isSpecialization hB Z hj
  have hadj : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
      ((fun f => Z.Qb f) '' (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))) =
      (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map
        (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
    (AlgHom.map_adjoin (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) _).symm
  have hden : ∀ l, ∃ g h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b,
      g ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)) ∧
      h ∈ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b)) ∧
      ‖Z.Qb h‖ = 1 ∧ F l = g / h := by
    intro l
    have h1 : Z.Qb (F l) ∈ (Z.R₁.R : Set Ω) := hQ l
    rw [hGen] at h1
    obtain ⟨g, hg₁, h, hh, hh1, he⟩ := h1
    rw [hadj] at hg₁ hh
    obtain ⟨g', hg', rfl⟩ := hg₁
    obtain ⟨h', hh', rfl⟩ := hh
    refine ⟨g', h', hg', hh', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.norm_eq_one_of_normValuation_eq_one hh1, Z.Qb.toRingHom.injective ?_⟩
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_div₀]
    exact he
  choose g h hgm hh hh1 hFe using hden
  refine ⟨Finset.univ.image h, fun c ϑ hth hK => ⟨m, fun l => ϑ (F l), fun l => ?_, ?_, ?_⟩⟩
  · show ϑ (F l) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) _
    have hϑh : ‖ϑ (h l)‖ = 1 := by
      rw [hK (h l) (Finset.mem_image_of_mem h (Finset.mem_univ l))]
      exact hh1 l
    have hϑadj : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))
        ((fun f => ϑ f) '' (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))) =
        (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (H₀ : Set (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b))).map
          (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) :=
      (AlgHom.map_adjoin (ϑ.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) _).symm
    refine ⟨ϑ (g l), ?_, ϑ (h l), ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.normValuation_eq_one_of_norm_eq_one hϑh, by rw [hFe l, map_div₀]⟩
    · rw [hϑadj]
      exact ⟨g l, hgm l, rfl⟩
    · rw [hϑadj]
      exact ⟨h l, hh l, rfl⟩
  · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.residuesAlgebraicIndependent_of_near hResiduesAlgIndep (hϑ c ϑ hth)
  · have hnear : ∀ x ∈ ϑ.fieldRange, ‖x‖ ≤ 1 →
        ∃ y ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b, ‖x - y‖ < 1 := by
      rintro _ ⟨f, rfl⟩ -
      have hcl := Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.apply_mem_closure_of_isSpecialization hLh hj hth f
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 hcl 1 one_pos
      exact ⟨y, hy, by rwa [dist_eq_norm] at hd⟩
    apply le_antisymm
    · exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.le_residueTrdeg_of_residuesAlgebraicIndependent_mem hg hAbh ϑ.fieldRange (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) hLe hnear
        (fun l => ⟨F l, rfl⟩) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.residuesAlgebraicIndependent_of_near hResiduesAlgIndep (hϑ c ϑ hth))
    · rw [hm]
      exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords.ResidueTrdegBound.residueTrdeg_le_of_near hg hAbh ϑ.fieldRange (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) hLe hnear

end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.AbsorbingWords
