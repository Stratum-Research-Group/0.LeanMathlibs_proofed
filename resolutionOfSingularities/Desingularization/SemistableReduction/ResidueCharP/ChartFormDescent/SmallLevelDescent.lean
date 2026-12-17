import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def EventuallyAmongSmallFormsUnder {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K)
    (P : FunctionFieldFormOverFracField g K → Prop) : Prop :=
  ∃ F₂ : FunctionFieldFormOverFracField g K, F₁ ≤ F₂ ∧ FormLE F₂ L ∧ ∀ F : FunctionFieldFormOverFracField g K, F₂ ≤ F → FormLE F L → F.ϖ = L.ϖ → P F

def SmallFormsUnderDirected : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F F' : FunctionFieldFormOverFracField g K),
    FormLE F L → FormLE F' L → ∃ F'' : FunctionFieldFormOverFracField g K, F ≤ F'' ∧ F' ≤ F'' ∧ FormLE F'' L

def ExistsCommonSmallLevelUnder : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (F₂ : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, (L i).toDiscreteSubfieldOver = L₀) → (∀ i, FormLE (F₂ i) (L i)) →
    ∃ (F₀' : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₂ i ≤ F i) ∧ (∀ i, (F i).toDiscreteSubfieldOver = F₀') ∧ (∀ i, FormLE (F i) (L i)) ∧
      F₀'.ϖ = L₀.ϖ

def VarietyLevelDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), FormLE F₁ L → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → IsCoveredByFormCharts L X → EventuallyAmongSmallFormsUnder L F₁ fun F => IsCoveredByFormCharts F X

def IdealLevelDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), FormLE F₁ L → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X 𝔱 →
    IsCoveredByFormCharts L X → IdealHasFormOnCharts L X 𝔱 → EventuallyAmongSmallFormsUnder L F₁ fun F => IdealHasFormOnCharts F X 𝔱

def SemistableLogChartDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (F₁ : FunctionFieldFormOverFracField g K)
    (A : Subalgebra g.vE.integer K), FormLE F₁ L → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A →
    (IsSemistableLogChartAt L (L.restrictSubalgebra A) ∨ IsGenericFiberChartAt L (L.restrictSubalgebra A)) →
    EventuallyAmongSmallFormsUnder L F₁ fun F => IsChartDefinedOverForm F A ∧ (IsSemistableLogChartAt F (F.restrictSubalgebra A) ∨ IsGenericFiberChartAt F (F.restrictSubalgebra A))

theorem EventuallyAmongSmallFormsUnder.and (hd : SmallFormsUnderDirected.{u}) {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {F₁ : FunctionFieldFormOverFracField g K} {P Q : FunctionFieldFormOverFracField g K → Prop} (hP : EventuallyAmongSmallFormsUnder L F₁ P) (hQ : EventuallyAmongSmallFormsUnder L F₁ Q) : EventuallyAmongSmallFormsUnder L F₁ fun F => P F ∧ Q F := by
  obtain ⟨Fa, ha1, haL, ha⟩ := hP
  obtain ⟨Fb, hb1, hbL, hb⟩ := hQ
  obtain ⟨Fc, hac, hbc, hcL⟩ := hd kk g K L Fa Fb haL hbL
  exact ⟨Fc, le_trans ha1 hac, hcL, fun F hF hFL hϖ => ⟨ha F (le_trans hac hF) hFL hϖ, hb F (le_trans hbc hF) hFL hϖ⟩⟩

theorem EventuallyAmongSmallFormsUnder.forall_mem_of_finite (hd : SmallFormsUnderDirected.{u}) {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {F₁ : FunctionFieldFormOverFracField g K} (hF₁ : FormLE F₁ L) {α : Type u} {s : Set α} (hs : s.Finite) {P : α → FunctionFieldFormOverFracField g K → Prop}
    (h : ∀ a ∈ s, EventuallyAmongSmallFormsUnder L F₁ (P a)) : EventuallyAmongSmallFormsUnder L F₁ fun F => ∀ a ∈ s, P a F := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨F₁, le_rfl, hF₁, fun _ _ _ _ a ha => absurd ha (Set.notMem_empty a)⟩
  | @insert a s _ _ ih =>
    obtain ⟨F₂, h1, h2, h3⟩ := (h a (Set.mem_insert a s)).and hd (ih fun b hb => h b (Set.mem_insert_of_mem a hb))
    refine ⟨F₂, h1, h2, fun F hF hFL hϖ b hb => ?_⟩
    rcases hb with rfl | hb
    · exact (h3 F hF hFL hϖ).1
    · exact (h3 F hF hFL hϖ).2 b hb

theorem eventually_hasSemistableLogChartCover (hd : SmallFormsUnderDirected.{u}) (he : SemistableLogChartDescends.{u}) {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]
    {L : FunctionFieldForm g K} {F₁ : FunctionFieldFormOverFracField g K} (hF₁ : FormLE F₁ L) {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (h : HasSemistableLogChartCover L V) :
    EventuallyAmongSmallFormsUnder L F₁ fun F => HasSemistableLogChartCover F V := by
  obtain ⟨s, hs, hV, hA⟩ := h
  obtain ⟨F₂, h1, h2, h3⟩ := EventuallyAmongSmallFormsUnder.forall_mem_of_finite hd hF₁ hs
    (P := fun A F => IsChartDefinedOverForm F A ∧ (IsSemistableLogChartAt F (F.restrictSubalgebra A) ∨ IsGenericFiberChartAt F (F.restrictSubalgebra A)))
    (fun A hAs => he kk g K L F₁ A hF₁ (hA A hAs).1 (hA A hAs).2.1 (hA A hAs).2.2)
  exact ⟨F₂, h1, h2, fun F hF hFL hϖ => ⟨s, hs, hV, fun A hAs => ⟨(hA A hAs).1, h3 F hF hFL hϖ A hAs⟩⟩⟩

end Desingularization.SemistableReduction.LevelIdeals
