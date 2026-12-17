import Desingularization.SemistableReduction.ResidueCharP.Dilatations.VerticalDilatation
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

private theorem forall₂_exists_mem_right {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂) :
    ∀ a ∈ l₁, ∃ b ∈ l₂, r a b := by
  induction h with
  | nil => intro a ha; cases ha
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hr⟩ := ih x hx
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

private theorem forall₂_exists_mem_left {α β : Type*} {r : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ r l₁ l₂) :
    ∀ b ∈ l₂, ∃ a ∈ l₁, r a b := by
  induction h with
  | nil => intro b hb; cases hb
  | cons hab _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨a, ha, hr⟩ := ih x hx
      exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

def ExistsResidueFrame [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    ∃ (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'), F'.X = normalizedResidueSpace Y ρ ∧ (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') ∧
      Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' ∧ Desingularization.SemistableReduction.BallPresentations.IsTorusPresentation F'.G tor' ∧ InducesReducedPresentation ρ A.c.tor tor'

structure InducesFamily (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) {ξ : Subalgebra L.valuation.integer L.FormField}
    {K' : Type u} [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.PresentationFamily A.F.X) (m' : Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X) : Prop where
  down : ∀ R' R, R' ∈ F'.X → LiesOverLevelPoint Y ρ R' R → ∀ i, L.restrictSubalgebra (m.A i) ≤ R → ∃ q' ∈ m'.presentationsAt R', InducesReducedPresentation ρ (m.p i) q'
  up : ∀ R' ∈ F'.X, ∀ q' ∈ m'.presentationsAt R', ∃ R i, LiesOverLevelPoint Y ρ R' R ∧ L.restrictSubalgebra (m.A i) ≤ R ∧ InducesReducedPresentation ρ (m.p i) q'
  πst : m'.IsStable F'.X (Desingularization.LogRegularModels.pullback F'.X F'.π)
  rad : ∀ i, (m'.p i).T = 0 ∨ ∀ R ∈ Desingularization.LogRegularModels.spec (m'.A i), (m'.p i).T ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback F'.X F'.π) R

def ExistsInducedFamilies [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j), VerticalSetting A L 𝔰 G Y ξ φ → CarriersHaveLevelForms A L →
    IsResidueMap L ξ ρ → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    ∃ M' : List (Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X), List.Forall₂ (InducesFamily A L Y ρ F') A.c.M M'

def ResidueMovesCommute [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K')
    (M' : List (Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X)), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → F'.X = normalizedResidueSpace Y ρ → InducesReducedPresentation ρ A.c.tor tor' →
    List.Forall₂ (InducesFamily A L Y ρ F') A.c.M M' →
    (∀ m ∈ M', ∀ R ∈ F'.X, ∀ q ∈ m.presentationsAt R, Desingularization.SemistableReduction.BallPresentations.Commutes R tor' q) ∧
      M'.Pairwise fun m m' => ∀ R ∈ F'.X, ∀ p ∈ m.presentationsAt R, ∀ q ∈ m'.presentationsAt R, Desingularization.SemistableReduction.BallPresentations.Commutes R p q

def UnitRadiusLogSubmersive [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K')
    (M' : List (Desingularization.SemistableReduction.BallPresentations.PresentationFamily F'.X)), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → F'.X = normalizedResidueSpace Y ρ → (∀ R' ∈ F'.X, F'.π R' = residueIdeal Y ρ φ R') →
    InducesReducedPresentation ρ A.c.tor tor' → List.Forall₂ (InducesFamily A L Y ρ F') A.c.M M' →
    ∀ m ∈ M', ∀ R ∈ F'.X, ∀ q ∈ m.presentationsAt R, Desingularization.LogRegularModels.IsUnitIn R q.T → Desingularization.SemistableReduction.BallPresentations.IsLogSubmersive (Desingularization.LogRegularModels.pullback F'.X F'.π) R (Desingularization.SemistableReduction.BallPresentations.composeList [tor', q])

theorem verticalRestriction_of_frame_family_comm_unit [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hF : ExistsResidueFrame g) (hM : ExistsInducedFamilies g) (hC : ResidueMovesCommute g) (hU : UnitRadiusLogSubmersive g) : VerticalRestrictionExists g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hc hρ
  obtain ⟨F', tor', hX, hπ, pp, hT, hti⟩ := hF A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨M', hM'⟩ := hM A L 𝔰 G Y ξ φ K' ρ F' h hc hρ hX hπ
  obtain ⟨hcT, hcc⟩ := hC A L 𝔰 G Y ξ φ K' ρ F' tor' M' h hρ hX hti hM'
  have hu := hU A L 𝔰 G Y ξ φ K' ρ F' tor' M' h hρ hX hπ hti hM'
  refine ⟨F', ⟨tor', hT, M', fun m hm => ?_, fun m hm => ?_, hcT, hcc, hu⟩, pp, ⟨hX, hπ, hti, ?_, ?_⟩⟩
  · obtain ⟨a, -, hr⟩ := forall₂_exists_mem_left hM' m hm
    exact hr.πst
  · obtain ⟨a, -, hr⟩ := forall₂_exists_mem_left hM' m hm
    exact hr.rad
  · rintro R' R hR' hb p (rfl | ⟨m, hm, i, rfl, hle⟩)
    · exact ⟨tor', Or.inl rfl, hti⟩
    · obtain ⟨m', hm', hr⟩ := forall₂_exists_mem_right hM' m hm
      obtain ⟨q', hq', hi⟩ := hr.down R' R hR' hb i hle
      exact ⟨q', Or.inr ⟨m', hm', hq'⟩, hi⟩
  · intro R' hR' m' hm' q' hq'
    obtain ⟨m, hm, hr⟩ := forall₂_exists_mem_left hM' m' hm'
    obtain ⟨R, i, hb, hle, hi⟩ := hr.up R' hR' q' hq'
    exact ⟨R, m.p i, hb, Or.inr ⟨m, hm, i, rfl, hle⟩, hi⟩

end Desingularization.SemistableReduction.LevelIdeals
