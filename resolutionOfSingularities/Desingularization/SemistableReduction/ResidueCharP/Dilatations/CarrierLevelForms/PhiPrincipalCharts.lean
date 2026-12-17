import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ArtinReesDilatation
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CenterLocalization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
open scoped NNReal

universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

structure IsPhiPrincipalChart (X : DilatationContext g) (O : Subalgebra X.L.valuation.integer X.L.FormField) (f : X.L.FormField) : Prop where
  ch : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O
  sub : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ X.Y
  le : O ≤ X.ξ
  mem : f ∈ O
  gen : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, X.φ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R {f}

def DilatationContext.normalizationChart (X : DilatationContext g) (O : Subalgebra X.L.valuation.integer X.L.FormField) : Subalgebra kk X.K' := Desingularization.LogRegularModels.normalization (imageSubalgebra X.ρ O)

def ExistsPhiPrincipalChartCover [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∃ (n : ℕ) (C : Fin n → Subalgebra X.L.valuation.integer X.L.FormField) (f : Fin n → X.L.FormField),
    (∀ i, IsPhiPrincipalChart X (C i) (f i)) ∧ ∀ R ∈ X.Y, R ≤ X.ξ → ∃ i, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (C i)

def ConductorExponentExists [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ O f, IsPhiPrincipalChart X O f → ∃ t : ℕ, ∀ fb, X.IsLiftOf f fb → ∀ z ∈ X.normalizationChart O, fb ^ t * z ∈ imageSubalgebra X.ρ O

def BlowupPointOnChart [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) : Prop :=
  ∀ (X : DilatationContext g) (D : MonomialData X.L), D.IsAdmissible X.ξ → X.Hypotheses D.monomialList → ∀ O f, IsPhiPrincipalChart X O f → ∀ (t s d : ℕ) (S : Set X.K'),
    (∀ fb, X.IsLiftOf f fb → ∀ z ∈ X.normalizationChart O, fb ^ t * z ∈ imageSubalgebra X.ρ O) → t + 1 ≤ s → 0 < d → S.Finite → Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (X.normalizationChart O) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) S →
    (∀ a' ∈ S, a' ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (X.normalizationChart O) S a' = Algebra.adjoin kk (((X.normalizationChart O : Subalgebra kk X.K') : Set X.K') ∪
      (fun z => z / a' ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal (X.normalizationChart O) ((Submodule.span (X.normalizationChart O) S ^ d : Submodule (X.normalizationChart O) X.K') : Set X.K'))) →
    ∀ P : LocalData X, P.s = s → P.d = d → P.IsAdapted D.monomialLevelList → P.R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O →
      imageSubalgebra X.ρ P.unitFractionAlgebra ∈ Desingularization.LogRegularModels.normalizedBlowup X.F'.X X.a ∧ ∃ z : X.K', X.IsLiftOf P.j z ∧ z ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X.F'.X X.F'.π) (imageSubalgebra X.ρ P.unitFractionAlgebra) ∧
        z ∈ Desingularization.LogRegularModels.pullback X.F'.X X.F'.π (imageSubalgebra X.ρ P.unitFractionAlgebra)

theorem IsPhiPrincipalChart.isAffineChart_normalizationChart_and_spec_subset {X : DilatationContext g} {𝒬 : List X.L.FormField} (hRC : ResidueChartSpec g) (hX : X.Hypotheses 𝒬) {O : Subalgebra X.L.valuation.integer X.L.FormField} {f : X.L.FormField} (h : IsPhiPrincipalChart X O f) :
    Desingularization.LogRegularModels.IsAffineChart (X.normalizationChart O) ∧ Desingularization.LogRegularModels.spec (X.normalizationChart O) ⊆ X.F'.X := by
  obtain ⟨-, h2⟩ := hRC X.A X.L X.𝔰 X.G X.Y X.ξ X.φ X.K' X.ρ hX.set hX.res
  obtain ⟨-, hc, hs⟩ := h2 O h.ch h.sub h.le
  refine ⟨hc, fun R' hR' => ?_⟩
  rw [hX.resV.X_eq]
  exact ((hs R').1 hR').1

theorem existsExponentsBlowupPoint_of_blowupPointOnChart [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) (hP : ExistsPhiPrincipalChartCover g) (hC : ConductorExponentExists g) (hT : BlowupPointOnChart g) : ExistsExponentsBlowupPoint g := by
  intro X D hD hX
  obtain ⟨n, C, f, hCf, hcov⟩ := hP X D hD hX
  have haI : Desingularization.LogRegularModels.IsCoherentIdeal X.F'.X (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) := (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.integralClosureAxioms kk).idl hX.st.1.1
  have h1 : ∀ i, ∃ t : ℕ, ∀ fb, X.IsLiftOf (f i) fb → ∀ z ∈ X.normalizationChart (C i), fb ^ t * z ∈ imageSubalgebra X.ρ (C i) := fun i => hC X D hD hX _ _ (hCf i)
  choose t ht using h1
  have h2 : ∀ i, ∃ S : Set X.K', S.Finite ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsGeneratedOn (X.normalizationChart (C i)) (Desingularization.SemistableReduction.BirationalAlgebra.integralClosureIdeal X.a) S := by
    intro i
    obtain ⟨hc, hs⟩ := (hCf i).isAffineChart_normalizationChart_and_spec_subset hRC hX
    obtain ⟨S, hSf, hSA, -, hS⟩ := haI _ hc hs
    exact ⟨S, hSf, hSA, hS⟩
  choose S hSf hS using h2
  have h3 : ∀ i, ∃ d₀ : ℕ, ∀ d ≥ d₀, ∀ a' ∈ S i, a' ≠ 0 → Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (X.normalizationChart (C i)) (S i) a' = Algebra.adjoin kk (((X.normalizationChart (C i) : Subalgebra kk X.K') : Set X.K') ∪
      (fun z => z / a' ^ d) '' Desingularization.LogRegularModels.integralClosureIdeal (X.normalizationChart (C i)) ((Submodule.span (X.normalizationChart (C i)) (S i) ^ d : Submodule (X.normalizationChart (C i)) X.K') : Set X.K')) :=
    fun i => Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizedBlowupChartEqAdjoinPow kk _ _ ((hCf i).isAffineChart_normalizationChart_and_spec_subset hRC hX).1 (hSf i) (hS i).1
  choose d₀ hd₀ using h3
  refine ⟨Finset.univ.sup t + 1, Finset.univ.sup d₀ + 1, by omega, fun P hs hd hP => ?_⟩
  obtain ⟨i, hi⟩ := hcov P.R hP.memY (hP.dom.1.trans hP.le)
  have hti : t i ≤ Finset.univ.sup t := Finset.le_sup (Finset.mem_univ i)
  have hdi : d₀ i ≤ Finset.univ.sup d₀ := Finset.le_sup (Finset.mem_univ i)
  exact hT X D hD hX _ _ (hCf i) (t i) _ _ (S i) (ht i) (by omega) (by omega) (hSf i) (hS i) (hd₀ i _ (by omega)) P hs hd hP hi

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
