import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.DilatationContext
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def ArtinReesAt (X : DilatationContext g) (s d c : ℕ) (M : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf X.L.valuation X.L.FormField) (x : X.L.FormField) (R : Subalgebra X.L.valuation.integer X.L.FormField) : Prop :=
  ∀ n : ℕ, ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (X.baseIdeal s d) (n + c)) M R, f / x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ →
    f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow (X.baseIdeal s d) n) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealMul (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal X.ξ) M) R

def ArtinReesUnitIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, ∃ c : ℕ, ∀ R ∈ X.Y, R ≤ X.ξ → ArtinReesAt X s d c Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal 1 R

def ArtinReesHIdeal [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ s d : ℕ, 1 ≤ s → ∃ c : ℕ, ∀ x ∈ D.monomialList, ∀ R ∈ X.Y, R ≤ X.ξ → ArtinReesAt X s d c (monomialMultipleIdeal X.L X.ξ x) x R

structure BlowupRingCondition {X : DilatationContext g} (M : ℕ) (P : LocalData X) : Prop where
  P1 : P.centerNonUnits = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span P.centerDilatedAlgebra P.idealQuotient
  resA : ∀ f ∈ P.centerDilatedAlgebra, ∃ c ∈ P.unitFractionAlgebra, f - c ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ
  small : ∀ f ∈ P.unitFractionAlgebra, f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn X.ξ → f / P.j ^ M ∈ P.centerNonUnits

def FirstBlowupRingOfArtinRees [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ (P : LocalData X) (c M : ℕ), P.IsAdapted D.monomialLevelList → ArtinReesAt X P.s P.d c Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal 1 P.R → c + M ≤ 2 * P.e → BlowupRingCondition M P

def ExistsExponentsBlowupPoint [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∃ s d : ℕ, 1 ≤ s ∧ ∀ P : LocalData X, P.s = s → P.d = d → P.IsAdapted D.monomialLevelList →
    imageSubalgebra X.ρ P.unitFractionAlgebra ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a ∧ ∃ z : X.K', X.IsLiftOf P.j z ∧ z ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) (imageSubalgebra X.ρ P.unitFractionAlgebra) ∧
      z ∈ Desingularization.LogRegularModels.pullback X.F'.X X.F'.π (imageSubalgebra X.ρ P.unitFractionAlgebra)

def ExistsCoordinatesOfMonomialResidue [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ (P : LocalData X) (M : ℕ), P.IsAdapted D.monomialLevelList → BlowupRingCondition (M + 1) P → imageSubalgebra X.ρ P.unitFractionAlgebra ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a →
    (∃ z : X.K', X.IsLiftOf P.j z ∧ z ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) (imageSubalgebra X.ρ P.unitFractionAlgebra) ∧ z ∈ Desingularization.LogRegularModels.pullback X.F'.X X.F'.π (imageSubalgebra X.ρ P.unitFractionAlgebra)) →
    ∃ co : LogCoordChoice P, MarginLiftData M co

theorem dilatationNonunits_of_firstBlowupRingOfArtinRees [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hK : ArtinReesUnitIdeal g) (hA : FirstBlowupRingOfArtinRees g) (hT : ExistsExponentsBlowupPoint g) (hC : ExistsCoordinatesOfMonomialResidue g) : ExistsMarginLiftData g := by
  intro X D hD hX
  obtain ⟨s, d, hs, hT⟩ := hT X D hD hX
  obtain ⟨c, hc⟩ := hK X D hD hX s d
  refine ⟨s, d, hs, fun M => ⟨c + (M + 1), fun P h1 h2 he hP => ?_⟩⟩
  obtain ⟨t1, t2⟩ := hT P h1 h2 hP
  have hk : ArtinReesAt X P.s P.d c Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal 1 P.R := by
    rw [h1, h2]; exact hc P.R hP.memY (hP.dom.1.trans hP.le)
  exact hC X D hD hX P M hP (hA X D hD hX P c (M + 1) hP hk (by omega)) t1 t2

structure IsResidueGenerator {X : DilatationContext g} (P : LocalData X) (Hf : Set X.L.FormField) (x h : X.L.FormField) : Prop where
  memH : h ∈ Hf
  mem : h ∈ monomialMultipleIdeal X.L X.ξ x P.R
  unit : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn X.ξ (h / x)
  res : ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, ∃ z ∈ P.residueImage, X.IsLiftOf (H / h) z

def ExistsResidueGenerator [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ (P : LocalData X) (M₁ : ℕ) (co : LogCoordChoice P), P.IsAdapted D.monomialLevelList → MarginLiftData M₁ co →
    ∀ x ∈ D.monomialList, ∃ h, IsResidueGenerator P Hf x h

def HIdealGeneratorUnitMultiple [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ Hf, X.FinitelyGenerates D.monomialList Hf → ∀ (P : LocalData X) (c M : ℕ) (co : LogCoordChoice P), P.IsAdapted D.monomialLevelList → MarginLiftData M co → c + M + 1 ≤ 2 * P.e →
    ∀ x ∈ D.monomialList, ArtinReesAt X P.s P.d c (monomialMultipleIdeal X.L X.ξ x) x P.R → ∀ h, IsResidueGenerator P Hf x h →
      (∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, H / h ∈ P.centerDilatedAlgebra) ∧
      ∀ H ∈ monomialMultipleIdeal X.L X.ξ x P.R, ∀ ν : Fin co.C.r → ℕ, (∀ i, ν i ≤ M) → ∀ ū : X.K', Desingularization.LogRegularModels.IsUnitIn P.residueImage ū →
        X.IsLiftOf (H / h) (ū * ∏ i, (co.C.e i : X.K') ^ ν i) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn P.centerDilatedAlgebra (H / (h * co.monomial fun i => (ν i : ℤ)))

theorem dilatationGenerators_of_hIdealGeneratorUnitMultiple [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hK : ArtinReesHIdeal g) (hG : ExistsResidueGenerator g) (hA : HIdealGeneratorUnitMultiple g) : ExistsPrincipalGenerators g := by
  intro X D hD hX Hf hHf s d hs M
  obtain ⟨c, hc⟩ := hK X D hD hX s d hs
  refine ⟨M, c + M + 1, fun P h1 h2 he hP co c1 => ?_⟩
  have hg := hG X D hD hX Hf hHf P M co hP c1
  classical
  refine ⟨fun x => if hx : x ∈ D.monomialList then (hg x hx).choose else 0, ?_⟩
  have key : ∀ x (hx : x ∈ D.monomialList), IsResidueGenerator P Hf x (if hx : x ∈ D.monomialList then (hg x hx).choose else 0) := by
    intro x hx
    rw [dif_pos hx]; exact (hg x hx).choose_spec
  have hk : ∀ x ∈ D.monomialList, ArtinReesAt X P.s P.d c (monomialMultipleIdeal X.L X.ξ x) x P.R := by
    intro x hx
    rw [h1, h2]; exact hc x hx P.R hP.memY (hP.dom.1.trans hP.le)
  exact ⟨fun x hx => ⟨(key x hx).memH, (key x hx).mem⟩, fun x hx => (key x hx).unit,
    fun x hx => (hA X D hD hX Hf hHf P c M co hP c1 (by omega) x hx (hk x hx) _ (key x hx)).1,
    fun x hx => (hA X D hD hX Hf hHf P c M co hP c1 (by omega) x hx (hk x hx) _ (key x hx)).2⟩

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
