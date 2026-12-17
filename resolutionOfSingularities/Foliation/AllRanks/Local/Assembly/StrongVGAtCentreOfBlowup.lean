import Foliation.AllRanks.Local.Assembly.GoodAtVarietyCentre

universe u

namespace Foliation.AllRanks.Local.Assembly

open Statement.RationalCharts Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

theorem strongVGAtCentre_of_steps_varietyCentre {n ρ : ℕ} (hP1 : Statement.ChartConclusionsHoldWithFrame.{u} n ρ) (hL : EnlargedListsAtCentre.{u} n ρ) (hG : GoodAtNormalisationOfVarietyCentre.{u} n ρ) :
    RelativeUniformizationOfRationalCharts.{u} n ρ := by
  intro hRL k Ω E _ _ _ _ _ _ _ D hD s AX hc hs π hπ W β hF AK w hw hLink fπ hfπ hpull hVG
  obtain ⟨Mon', Pos', Div', h1, h2, h3, hV', hC', hLC⟩ :=
    hL k Ω E D hD s AX hc hs π hπ W β hF AK w hw hLink fπ hfπ hpull hVG
  obtain ⟨C, hR, hGG⟩ := hRL k Ω E (D.withLists Mon' Pos' Div') hV' hC'
  obtain ⟨hβ, hv3⟩ := hLC C hR
  have hG1 := chartRootPowers_mem_K hV'.1.toIsValidWithoutGoodOrDensity hR
  have hLink' : IsLinkedToModel (D.withLists Mon' Pos' Div') W AK w := hLink
  have hP := hP1 k Ω E (D.withLists Mon' Pos' Div') hV'.1.toIsValidWithoutGoodOrDensity hC' C hR s AX hc hs π hπ W β hF AK w hw
    hLink' hβ
  obtain ⟨W₁, hW₁, y₁, hy₁, hcy, hS, JA, -, -, -, hnote⟩ := hP.blowup
  obtain ⟨-, -, -, -, hwd⟩ := hP.Sn_isWeakKummerData y₁ hcy hS

  have hpt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint y₁ := by
    haveI : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
    obtain ⟨J, hQ, hW₁eq⟩ := hW₁
    have hvar := (normalizedBlowupIsVariety k D.K 0 (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1) W J hF.2.1
      (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).grading_isCoveredByInvariantCharts hQ.1 hQ.2.1).1
    obtain ⟨⟨sA, -, -, hsA, hWeq⟩, -⟩ := hvar
    have hy : y₁ ∈ normalizedBlowup W J := by
      have : W₁ = normalizedBlowup W J := hW₁eq
      rw [← this]; exact hy₁
    rw [hWeq] at hy
    obtain ⟨A, hA, hyA⟩ := Set.mem_iUnion₂.1 hy
    exact ⟨A, hsA A hA, hyA⟩
  have hgg := hG k Ω E (D.withLists Mon' Pos' Div') hV' hC' C hR hGG W AK w _ hP y₁ hpt hcy hS
  obtain ⟨fπ₁, hfπ₁, hpull₁, a, ha, hu⟩ := hv3 hP W₁ hW₁ y₁ hy₁ hcy hS
  exact ⟨W₁, hW₁, Mon', Pos', Div', h1, h2, h3, hV', hC', C, hR, hGG, y₁, hy₁, hcy, hS, hG1,
    ⟨fπ₁, hfπ₁, hpull₁, ⟨hwd, hgg⟩, a, ha, hu⟩, hβ, hnote⟩

theorem strongVGAtCentre_given_localUniformization (n ρ : ℕ) : RelativeUniformizationOfRationalCharts.{u} n ρ :=
  strongVGAtCentre_of_steps_varietyCentre (TowerCharts.rationalChartBlowup n ρ) (enlargedListsAtCentre n ρ) (goodAtNormalisationOfVarietyCentre n ρ)

theorem strongVGAtCentre_all_of_localUniformization (hRL : Statement.RationalChartsExistAllDims.{u}) : RelativeUniformization.{u} :=
  strongVGAtCentre_all_of_given hRL strongVGAtCentre_given_localUniformization

end Foliation.AllRanks.Local.Assembly
