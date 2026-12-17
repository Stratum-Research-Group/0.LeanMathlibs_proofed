import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelGoodLocus
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

structure SeparationData (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : IdealSheaf L.valuation L.FormField) (D : Set (Subalgebra L.valuation.integer L.FormField))
    (ξ : Subalgebra L.valuation.integer L.FormField) (𝔰₂ : IdealSheaf L.valuation L.FormField) (Ap Am : ModelSpace L.valuation L.FormField) (σ : IdealSheaf L.valuation L.FormField) : Prop where
  gmod : GoodLocusModel A L φs 𝔰₂
  cover : levelModel A L 𝔰₂ = Ap ∪ Am
  opm : IsOpenSubspace Am (levelModel A L 𝔰₂)
  lgm : ∀ R ∈ Am, IsLogChartPoint L Am R
  notp : ∀ ξ' ∈ D, ∀ R ∈ levelModel A L 𝔰₂, R ≤ ξ' → R ∉ Ap
  setV : VerticalSetting A L 𝔰₂ (goodLocus A L φs) Ap ξ (pullback (L.formSpace A.variety) φs)
  sig : PrincipalStableEnlargement A L Ap (pullback (L.formSpace A.variety) φs) σ
  le : ∀ R ∈ Ap, R ∈ Am → σ R ⊆ pullback (L.formSpace A.variety) φs R

def SeparationExists (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs →
    ∀ (D : Set (Subalgebra L.valuation.integer L.FormField)) (ξ : Subalgebra L.valuation.integer L.FormField) (𝔰 : IdealSheaf L.valuation L.FormField),
      (∀ ξ' ∈ D, IsStratum A L φs ξ') → (∀ ξ' ∈ D, ∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ' → ξ'' ∈ D) →
      IsStratum A L φs ξ → ξ ∉ D → (∀ ξ'', IsStratum A L φs ξ'' → ξ'' ≤ ξ → ξ'' ≠ ξ → ξ'' ∈ D) →
      GoodLocusModel A L φs 𝔰 → LogSmoothBelow A L 𝔰 D → ∃ 𝔰₂ Ap Am σ, SeparationData A L φs D ξ 𝔰₂ Ap Am σ

def DilatationAfterSeparation (g : RankOneBase kk) : Prop :=
  ∀ (A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE) (L : FunctionFieldForm g A.K) (φs : IdealSheaf L.valuation L.FormField), IsAdmissibleLevel A L → LevelGoodLocusData A L φs →
    ∀ (D : Set (Subalgebra L.valuation.integer L.FormField)) (ξ : Subalgebra L.valuation.integer L.FormField) (𝔰₂ : IdealSheaf L.valuation L.FormField) (Ap Am : ModelSpace L.valuation L.FormField) (σ J : IdealSheaf L.valuation L.FormField),
      SeparationData A L φs D ξ 𝔰₂ Ap Am σ → IsVerticalDilatationIdeal A L Ap ξ (pullback (L.formSpace A.variety) φs) σ J → ∃ 𝔰', GoodLocusModel A L φs 𝔰' ∧ LogSmoothBelow A L 𝔰' (insert ξ D)

theorem extendLogSmoothBelowStratum_of_separationExists (hSep : SeparationExists g) (hLS : VerticalResolutionLemma g) (hGl : DilatationAfterSeparation g) : ExtendLogSmoothBelowStratum g := by
  intro A L φs hL hG D ξ 𝔰 h1 h2 h3 h4 h5 hs hlg
  obtain ⟨𝔰₂, Ap, Am, σ, ho⟩ := hSep A L φs hL hG D ξ 𝔰 h1 h2 h3 h4 h5 hs hlg
  obtain ⟨J, hJ⟩ := hLS A L 𝔰₂ (goodLocus A L φs) Ap ξ (pullback (L.formSpace A.variety) φs) σ ho.setV hG.carr ho.sig
  exact hGl A L φs hL hG D ξ 𝔰₂ Ap Am σ J ho hJ

end Desingularization.SemistableReduction.LevelIdeals
