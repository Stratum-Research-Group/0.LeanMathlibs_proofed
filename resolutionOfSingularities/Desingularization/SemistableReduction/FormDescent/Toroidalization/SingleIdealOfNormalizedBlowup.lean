import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.FormsOfVarietiesAndIdeals
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Mathlib
open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ExistsFormWithVarietyAndIdealOnCharts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K),
      IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I → ∀ L₁ : FunctionFieldForm g K,
      ∃ L₂ : FunctionFieldForm g K, L₁ ≤ L₂ ∧ ∀ L : FunctionFieldForm g K, L₂ ≤ L → IsCoveredByFormCharts L X ∧ IdealHasFormOnCharts L X I

def ExistsSingleIdealOfNormalizedBlowupComp : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk), Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (I 𝔨 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (L : FunctionFieldForm g K),
      IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X I (groundConstantIdealOnBase g K) →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨 →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨 (groundConstantIdealOnBase g K) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨) →
      IsCoveredByFormCharts L X → IdealHasFormOnCharts L X I → IsCoveredByFormCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) → IdealHasFormOnCharts L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨 →
      ∃ 𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X 𝔱 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱 = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) 𝔨 ∧ IdealHasFormOnCharts L X 𝔱

theorem fieldSemistable_of_levelOneIdeal_of_horizontal (h1 : ExistsFormWithVarietyAndIdealOnCharts.{u}) (h2 : ExistsSingleIdealOfNormalizedBlowupComp.{u}) (h3 : MemOfHorizontalMemNormalizedBlowup.{u}) : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.ExistsSemistableBlowupFormOfGoodBlowup.{u} := by
  intro p _ kk _ _ _ g rft gm ssr h K _ _ X hF hV hh L₁
  choose I hI hIc hIv hIg using fun i => gm (K i) (X i) (hF i) (hV i) (hh i)
  choose L₂ hL₁₂ hL₂ using fun i => h1 p kk g rft (K i) (X i) (I i) (hF i) (hV i) (hI i) (L₁ i)
  obtain ⟨L₀, L, 𝔨, hle, hlev, h𝔨, -, -, hlv, hss⟩ :=
    ssr h K (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (I i)) hF hIv hIg L₂
  choose 𝔱 h𝔱 h𝔱c h𝔱e h𝔱l using fun i => h2 p kk g rft (K i) (X i) (I i) (𝔨 i) (L i) (hF i) (hV i) (hI i) (hIc i) (hIv i)
    (h𝔨 i).1 (h𝔨 i).2.1 (h𝔨 i).2.2 ((hL₂ i) (L i) (hle i)).1 ((hL₂ i) (L i) (hle i)).2 (hlv i).1 (hlv i).2.1
  refine ⟨L₀, L, 𝔱, fun i => le_trans (hL₁₂ i) (hle i), hlev,
    fun i => ⟨h𝔱 i, h𝔱c i, by rw [h𝔱e i]; exact (h𝔨 i).2.2⟩,
    fun i => ⟨((hL₂ i) (L i) (hle i)).1, h𝔱l i, by rw [h𝔱e i]; exact (hlv i).2.2⟩,
    fun i R hR hv => hh i R (h3 kk g (K i) (X i) (𝔱 i) (hV i) (h𝔱 i) (h𝔱c i) R hR hv) hv,
    fun i R hR hv => hss i R (by rw [← h𝔱e i]; exact hR) hv⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
