import Desingularization.SemistableReduction.ResidueCharP.Dilatations.InducedFamilies
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

def IsInducedPresentation {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {K' : Type u} [Field K'] [Algebra kk K']
    {Ξ : Type u} [CommRing Ξ] (ι : Ξ →+* K) (r : Ξ →+* K') (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') : Prop :=
  ∃ h : p.N = p'.N, (∀ a, p'.ε (Fin.cast h a) = p.ε a) ∧ (∃ t : Ξ, ι t = p.T ∧ p'.T = r t) ∧
    ∀ (f : Ξ) (d : Fin p.N →₀ ℕ), ∃ c : Ξ, ι c = coeff d (p.τ (ι f)) ∧ coeff (d.mapDomain (Fin.cast h)) (p'.τ (r f)) = r c

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {K' : Type u} [Field K'] [Algebra kk K']

noncomputable def subalgebraToField (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) : ξ →+* K := L.incl.comp ξ.val.toRingHom

theorem induces_iff_induces_comp_inclusion (ρ : ξ →+* K') (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation g.vE K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K') : InducesReducedPresentation ρ p p' ↔ IsInducedPresentation (subalgebraToField L ξ) ρ p p' := Iff.rfl

structure IsResidueMapExtension (L : FunctionFieldForm g K) (ξ : Subalgebra L.valuation.integer L.FormField) (ρ : ξ →+* K') (ρo : L.baseChangePoint ξ →+* K') : Prop where
  ext : ∀ (f : ξ) (h : L.incl (f : L.FormField) ∈ L.baseChangePoint ξ), ρo ⟨L.incl (f : L.FormField), h⟩ = ρ f
  const : ∀ c : g.vE.integer, ρo (algebraMap g.vE.integer (L.baseChangePoint ξ) c) = algebraMap kk K' (g.ρ c)
end

def ExistsResidueMapAndCenter (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    ∃ ρo : L.baseChangePoint ξ →+* K', IsResidueMapExtension L ξ ρ ρo ∧ ∀ R' R, LiesOverLevelPoint Y ρ R' R →
      ∃ R₀ ∈ A.variety, R₀ ≤ L.baseChangePoint ξ ∧ (∀ f : L.baseChangePoint ξ, (f : A.K) ∈ R₀ → ρo f ∈ R') ∧ L.restrictSubalgebra R₀ ≤ R ∧
        ∀ m ∈ A.c.M, ∀ i, L.restrictSubalgebra (m.A i) ≤ R → R₀ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (m.A i)

def ResidueChartSpec (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    (∀ R' R₁ R₂, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' → LiesOverLevelPoint Y ρ R' R₁ → LiesOverLevelPoint Y ρ R' R₂ → R₁ = R₂) ∧
    ∀ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y → O ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O ξ ∧ Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) ∧
      ∀ R', R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) ↔ R' ∈ normalizedResidueSpace Y ρ ∧ ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, LiesOverLevelPoint Y ρ R' R

def ExistsFiniteChartCover (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField), IsAdmissibleLevel A L → DefinesLevelModel A L 𝔰 →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y (levelModel A L 𝔰) → ∀ m ∈ A.c.M, ∀ i, ∃ (n : ℕ) (C : Fin n → Subalgebra L.valuation.integer L.FormField),
      (∀ a, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (C a) ∧ L.restrictSubalgebra (m.A i) ≤ C a ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (C a) ⊆ Y ∧ PresentationPreserves L (m.p i) (C a : Set L.FormField)) ∧
      ∀ R ∈ Y, L.restrictSubalgebra (m.A i) ≤ R → ∃ a, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (C a)

def IsLocalizationOfChartAtVertical (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K), IsAdmissibleLevel A L → ∀ m ∈ A.c.M, ∀ i, ∀ S ∈ L.formSpace A.variety, IsInClosedFiber L S → L.restrictSubalgebra (m.A i) ≤ S → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf (L.restrictSubalgebra (m.A i)) S

def RadiusIsMonomial (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    ∀ R' R, LiesOverLevelPoint Y ρ R' R → ∀ m ∈ A.c.M, ∀ i, L.restrictSubalgebra (m.A i) ≤ R → ∀ t : L.FormField, L.incl t = (m.p i).T → t ∈ monomialsAtPoint L R

def MonomialResidueIsMonomial (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ξ : Subalgebra L.valuation.integer L.FormField)
    (φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) (K' : Type u) [Field K'] [Algebra kk K'] (ρ : ξ →+* K'), VerticalSetting A L 𝔰 G Y ξ φ → IsResidueMap L ξ ρ →
    ∀ R' ∈ normalizedResidueSpace Y ρ, ∀ R, LiesOverLevelPoint Y ρ R' R → ∀ a : ξ, (a : L.FormField) ∈ monomialsAtPoint L R → ρ a ≠ 0 → ρ a ∈ Desingularization.LogRegularModels.monomials (residueIdeal Y ρ φ) R'

def CarrierBaseChange (kk : Type u) [Field kk] : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (K : Type u) [Field K] [Algebra k K] (K' : Type u) [Field K'] [Algebra kk K']
    (A₀ : Subalgebra vk.integer K) (Ā : Subalgebra kk K') (φ₀ : A₀ →+* K') (p : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LocalPresentation vk K) (p' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'),
    p.IsAlgebraicOn A₀ → Desingularization.LogRegularModels.IsAffineChart Ā → (∀ a, φ₀ a ∈ Ā) → IsInducedPresentation A₀.val.toRingHom φ₀ p p' → (∀ x : K', ∃ a b : A₀, φ₀ b ≠ 0 ∧ x = φ₀ a / φ₀ b) →
    Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs p'.τ Ā → p'.IsAlgebraicOn Ā

end Desingularization.SemistableReduction.LevelIdeals
