import Desingularization.SemistableReduction.ResidueCharP.Dilatations.GoodIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChartFace
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def TermMemMonomialIdealImpliesFace : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField),
    IsLogChartWith L A' t e z → ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', ∀ 𝔞 ⊆ polytopeMonoidNonzero L.toDiscreteSubfieldOver t,
      (∀ q ∈ 𝔞, ∀ q' ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, (q.1 * q'.1, q.2 + q'.2) ∈ 𝔞) →
      ∀ q ∈ polytopeMonoidNonzero L.toDiscreteSubfieldOver t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ monomialIdeal L e 𝔞 S → ∃ u ∈ unitFace L t e S, (q.1 * u.1, q.2 + u.2) ∈ 𝔞

def ResidueChartIsEtaleLogChart (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A' : Subalgebra L.valuation.integer L.FormField) (r s m : ℕ) (t : Fin m → Fin r → g.Ebˣ)
    (e : Fin r → L.FormFieldˣ) (z : Fin s → L.FormField), IsLogChartWith L A' t e z → ∀ ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A', MaximalIdealMonomial L ξ →
    ∀ (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), IsResidueMap L ξ ρ →
    ∃ (r' : ℕ) (eb : Fin r' → K'ˣ) (Q : AddSubmonoid (Fin r' → ℤ)) (W : Fin s → K') (a₀ : Fin r' → ℤ),
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (fun _ => {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a₀}) (imageSubalgebra ρ A') eb Q (Fin.elim0 : Fin 0 → K') W a₀ ∧
      (∀ a ∈ Q, ∃ x : ξ, (x : L.FormField) ∈ monomialsAtPoint L A' ∧ ρ x = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a) ∧
      ∀ q ∈ unitFace L t e ξ, ∀ x : ξ, (x : L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q → ∃ a ∈ Q, ∃ c : kk, c ≠ 0 ∧ ρ x = algebraMap kk K' c * Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial eb a

def ResidueIdealStableOfStrictlyStable [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ σ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y σ → (∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt σ R) → IsStrictlyStable A L Y σ → (∀ R ∈ Y, φ R ⊆ σ R) → IsResidueMap L ξ ρ →
    IsVerticalRestriction A L Y φ ρ F' c' →
    c'.IsStable F'.X (residueIdeal Y ρ σ) ∧ ∀ R' ∈ F'.X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (residueIdeal Y ρ σ) R'

def ResiduePointGoodOverLogPoint [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X),
    VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → ∀ R' ∈ F'.X, ∀ R, LiesOverLevelPoint Y ρ R' R → IsLogChartPoint L Y R →
    Desingularization.LogRegularModels.IsLogRegular F'.π R' ∧ (∀ y ∈ R', ∃ f : ξ, (f : L.FormField) ∈ R ∧ ρ f = y) ∧
      ∀ m ∈ Desingularization.LogRegularModels.monomials F'.π R', ∃ x : ξ, (x : L.FormField) ∈ monomialsAtPoint L R ∧ Desingularization.LogRegularModels.IsUnitIn R' (m / ρ x)

def DeltaProdIdealIsMonomial [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K') (F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j) (c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X)
    (𝒬 : List L.FormField), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ → IsVerticalRestriction A L Y φ ρ F' c' → (∀ x ∈ 𝒬, x ∈ monomialsAtPoint L ξ) →
    ∀ R' ∈ F'.X, ∀ R, LiesOverLevelPoint Y ρ R' R → IsLogChartPoint L Y R → Desingularization.LogRegularModels.IsMonomialIdeal F'.π (deltaProdIdeal Y ρ 𝒬) R'

theorem verticalResolutionHypotheses_of_stable_good_monomial [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hS : ResidueIdealStableOfStrictlyStable g) (hT : ResiduePointGoodOverLogPoint g) (hD : DeltaProdIdealIsMonomial g) : VerticalResolutionHypotheses g := by
  intro A L 𝔰 G Y ξ φ σ K' _ _ ρ F' c' 𝒬 h hσ hρ hres h𝒬
  obtain ⟨h1, h2⟩ := hS A L 𝔰 G Y ξ φ σ K' ρ F' c' h hσ.idl hσ.pr hσ.sst hσ.le hρ hres
  refine ⟨h1, h2, fun R' hR' hn => ?_⟩
  have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
  obtain ⟨R, hb, -⟩ := hR'r
  have hlg : IsLogChartPoint L Y R := by
    refine hσ.lg R hb.1 fun h1 => hn ?_
    exact Submodule.subset_span ⟨R, hb, ⟨1, h1, map_one ρ⟩⟩
  exact ⟨(hT A L 𝔰 G Y ξ φ K' ρ F' c' h hρ hres R' hR' R hb hlg).1,
    hD A L 𝔰 G Y ξ φ K' ρ F' c' 𝒬 h hρ hres h𝒬 R' hR' R hb hlg⟩

end Desingularization.SemistableReduction.LevelIdeals
